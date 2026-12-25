--------------------------- MODULE FastAddIndex ---------------------------
EXTENDS Integers, FiniteSets, Sequences, TLC

\* A bounded, single-index abstraction of TiDB fast add-index.
\* PreFixWriteOnlyBackfill=TRUE models the bug fixed by pingcap/tidb#74297.
\* PreFixDuplicateLookup=TRUE models the same-handle tombstone lookup before
\* pingcap/tidb#74429.
\* PreFixRetainedTempInsertLookup=TRUE trusts retained d/m inserts before the
\* fix in #74429 that reads the normal key once its contents are authoritative.
\* PreFixSkippedTempCleanup=TRUE retains skipped temporary history before
\* the merge-worker cleanup fix in pingcap/tidb#74429.
\* Each row has either one indexed value or no row. A pair is <<row, value>>.
CONSTANTS Nodes, Sessions, Rows, Values, NoValue, EnableMDL,
          UniqueIndex, SkipUniqueCheck, TxnMode, CommitMode,
          SkipReadyBarrier, SkipSchemaCheck, SkipAsyncWindow,
          PreFixWriteOnlyBackfill, PreFixDuplicateLookup,
          PreFixRetainedTempInsertLookup,
          PreFixSkippedTempCleanup,
          AllowReadOnlyTxnStart
ASSUME /\ Nodes # {} /\ Sessions # {} /\ Rows # {} /\ Values # {}
       /\ NoValue \notin Values
       /\ EnableMDL \in BOOLEAN
       /\ UniqueIndex \in BOOLEAN
       /\ SkipUniqueCheck \in BOOLEAN
       /\ TxnMode \in {"optimistic", "pessimistic"}
       /\ CommitMode \in {"legacy", "2PC", "1PC", "async"}
       /\ SkipReadyBarrier \in BOOLEAN
       /\ SkipSchemaCheck \in BOOLEAN
       /\ SkipAsyncWindow \in BOOLEAN
       /\ PreFixWriteOnlyBackfill \in BOOLEAN
       /\ PreFixDuplicateLookup \in BOOLEAN
       /\ PreFixRetainedTempInsertLookup \in BOOLEAN
       /\ PreFixSkippedTempCleanup \in BOOLEAN
       /\ AllowReadOnlyTxnStart \in BOOLEAN

Pairs == Rows \X Values
Clients == Nodes \X Sessions
NodeClients(n) == {<<n, s>> : s \in Sessions}
NoTxn == -1
\* A third element keeps this sentinel outside Nodes \X Sessions.
NoClient == <<NoTxn, NoTxn, NoTxn>>
Stages == 0..7
\* 0 None, 1 DeleteOnly, 2 WriteOnly, 3 WriteReorganization/Running,
\* 4 ReadyToMerge, 5 Merging, 6 Inapplicable, 7 Public.

VARIABLES stage, loaded, acknowledged, txnVersion, txnRow, txnValid,
          txnPrepared, txnNewValue, rowLock, valueLock,
          rows, snapshot,
          snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder, mergeSeen,
          ddlRejected
vars == <<stage, loaded, acknowledged, txnVersion, txnRow, txnValid,
          txnPrepared, txnNewValue, rowLock, valueLock,
          rows, snapshot,
          snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder, mergeSeen,
          ddlRejected>>
nonRejectVars ==
    <<stage, loaded, acknowledged, txnVersion, txnRow, txnValid,
      txnPrepared, txnNewValue, rowLock, valueLock, rows, snapshot,
      snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder, mergeSeen>>

PairFor(r, v) == IF v = NoValue THEN {} ELSE {<<r, v>>}
\* A non-NULL unique key has one value and stores its owning row handle.
IndexPut(i, r, v) ==
    IF v = NoValue THEN i
    ELSE IF UniqueIndex THEN (i \ {<<q, v>> : q \in Rows}) \cup {<<r, v>>}
    ELSE i \cup {<<r, v>>}
IndexDelete(i, r, v) == i \ PairFor(r, v)
IndexDeleteKey(i, r, v) ==
    IF UniqueIndex THEN i \ {<<q, v>> : q \in Rows}
    ELSE IndexDelete(i, r, v)
\* Distinct writes preserve other handles' latest entries, including writes
\* that skip duplicate checking. The map abstracts the retained encoded history.
TempWrite(t, r, v, mark) ==
    IF v = NoValue THEN t ELSE [t EXCEPT ![<<r, v>>] = mark]
\* FilterOverwritten keeps the last occurrence of each handle in order.
\* Maintaining that order on write bounds the history without changing
\* the current marker, the reverse owner scan, or the order of replay.
TempOrderWrite(t, r, v) ==
    IF ~UniqueIndex \/ v = NoValue THEN t
    ELSE [t EXCEPT ![v] = Append(SelectSeq(@, LAMBDA q: q # r), r)]
LatestTemp(v) ==
    IF tempOrder[v] = <<>> THEN NoClient
    ELSE <<tempOrder[v][Len(tempOrder[v])], v>>
WriteOnlyDeleteMark == IF PreFixWriteOnlyBackfill THEN "bDelete" ELSE "dDelete"
WriteOnlyAddMark == IF PreFixWriteOnlyBackfill THEN "bAdd" ELSE "dAdd"
ExpectedIndex == UNION {PairFor(r, rows[r]) : r \in Rows}
AllAcknowledged == \A n \in Nodes : acknowledged[n] = stage
\* Lookup starts at the last physical record even when it is a DELETE
\* for another handle and an earlier INSERT has not been backfilled yet.
CurrentTemp(r, v) ==
    IF UniqueIndex /\ LatestTemp(v) # <<r, v>>
    THEN "absent" ELSE tempIndex[<<r, v>>]
TempLive(r, v) == CurrentTemp(r, v) \in {"dAdd", "bAdd", "mAdd"}
NormalKeyIsCurrent(ver, mark) ==
    mark \in {"mAdd", "mDelete"} \/
    (mark \in {"dAdd", "dDelete"} /\ ver \in {4, 5})
TempInsertVisible(ver, r, v) ==
    TempLive(r, v) /\
    (PreFixRetainedTempInsertLookup \/
     ~NormalKeyIsCurrent(ver, CurrentTemp(r, v)))
\* tempIndex retains the last record for each handle/value, equivalent to
\* stopping at the first matching owner in a reverse scan of physical history.
\* INSERTs and m deletes stop the scan without suppressing the normal key;
\* d deletes also preserve it for a double-writing reader.
OwnerHistoryDeletesNormal(ver, r, v) ==
    tempIndex[<<r, v>>] = "bDelete" \/
    (tempIndex[<<r, v>>] = "dDelete" /\ ver \notin {4, 5})
\* Inapplicable/Public readers use only the normal key. Earlier unique readers
\* use the normal key for m inserts, and for d inserts read with double-write
\* schema; other temp inserts return their stored handle. A temp delete naming
\* a different handle checks the normal owner's retained history, then its row.
\* For the same handle, mDelete cannot hide the key. A dDelete hides it
\* only for WriteOnly and Running readers. A bDelete always hides it.
\* The pre-fix lookup incorrectly hid the normal key for every delete marker.
NormalLive(ver, r, v) ==
    LET current == IF UniqueIndex THEN LatestTemp(v) ELSE <<r, v>>
        mark == IF current \in Pairs THEN tempIndex[current] ELSE "absent"
    IN <<r, v>> \in normalIndex /\
       (ver \notin {2, 3, 4, 5} \/
        IF UniqueIndex /\ mark \in {"dAdd", "bAdd", "mAdd"}
        THEN ~PreFixRetainedTempInsertLookup /\ NormalKeyIsCurrent(ver, mark)
        ELSE IF UniqueIndex /\ mark \in {"dDelete", "bDelete", "mDelete"}
                /\ current[1] # r
        THEN ~OwnerHistoryDeletesNormal(ver, r, v) /\ rows[r] # NoValue
        ELSE mark \notin {"dDelete", "bDelete", "mDelete"} \/
             (~PreFixDuplicateLookup /\
              NormalKeyIsCurrent(ver, mark)))
VisibleOwners(ver, v) ==
    {q \in Rows :
        NormalLive(ver, q, v) \/
        (ver \in {2, 3, 4, 5} /\ TempInsertVisible(ver, q, v))}
UniqueCandidate(c, v) ==
    IF ~UniqueIndex \/ SkipUniqueCheck \/ v = NoValue \/
       txnVersion[c] < 2 THEN TRUE
    \* index.Create rejects every returned duplicate handle, including the
    \* candidate's own handle when a stale temp insert survived schema sync.
    ELSE /\ VisibleOwners(txnVersion[c], v) = {}
         /\ (valueLock[v] = NoClient \/ valueLock[v] = c)
IngestConflict(r) ==
    snapshot[r] # NoValue /\
    \E q \in Rows \ {r} : <<q, snapshot[r]>> \in normalIndex
\* A unique physical key covers every handle for one value. A non-unique
\* key includes the handle. Check the batch before applying any mutations.
KeyPairs(p) == IF UniqueIndex THEN Rows \X {p[2]} ELSE {p}
Replayable(p) == tempIndex[p] \in {"bAdd", "bDelete"}
ReplayOrder(p) ==
    LET v == p[2]
        order == IF UniqueIndex THEN tempOrder[v] ELSE <<p[1]>>
    IN SelectSeq(order, LAMBDA r: Replayable(<<r, v>>))

\* batchCheckTemporaryUniqueKey removes only matching deletes from its
\* duplicate-check map. A different missing owner can cause a physical
\* delete without changing that map, so keep the two results separate.
ReplayOne(batch, r, v) ==
    LET pair == <<r, v>>
        put == tempIndex[pair] = "bAdd"
        others == {q \in Rows \ {r} : <<q, v>> \in batch.checked}
        skip == UniqueIndex /\ (IF put THEN pair \in batch.checked
                                ELSE \E q \in others : rows[q] # NoValue)
    IN [checked |-> IF put THEN IndexPut(batch.checked, r, v)
                    ELSE IndexDelete(batch.checked, r, v),
        result |-> IF skip THEN batch.result
                   ELSE IF put THEN IndexPut(batch.result, r, v)
                   ELSE IndexDeleteKey(batch.result, r, v),
        conflict |-> batch.conflict \/
                     (UniqueIndex /\ ~SkipUniqueCheck /\ put /\ others # {}),
        retire |-> batch.retire \/ ~PreFixSkippedTempCleanup \/ ~skip]
MergeBatch(p) ==
    LET order == ReplayOrder(p)
        batch[i \in 0..Len(order)] ==
            IF i = 0 THEN [checked |-> normalIndex, result |-> normalIndex,
                           conflict |-> FALSE, retire |-> FALSE]
            ELSE ReplayOne(batch[i-1], order[i], p[2])
    IN batch[Len(order)]
ReleaseValue(c) ==
    IF UniqueIndex /\ txnPrepared[c] /\ txnNewValue[c] # NoValue
    THEN IF valueLock[txnNewValue[c]] = c
         THEN [valueLock EXCEPT ![txnNewValue[c]] = NoClient]
         ELSE valueLock
    ELSE valueLock
SchemaCheckPass(c) ==
    EnableMDL \/ SkipSchemaCheck \/ txnVersion[c] = loaded[c[1]]
OldPreparedDrained(ver) ==
    CommitMode = "2PC" \/
    \A c \in Clients : ~txnPrepared[c] \/ txnVersion[c] >= ver

Init ==
    /\ stage = 0
    /\ loaded = [n \in Nodes |-> 0]
    /\ acknowledged = [n \in Nodes |-> 0]
    /\ txnVersion = [c \in Clients |-> NoTxn]
    /\ txnRow = [c \in Clients |-> NoTxn]
    /\ txnValid = [c \in Clients |-> TRUE]
    /\ txnPrepared = [c \in Clients |-> FALSE]
    /\ txnNewValue = [c \in Clients |-> NoValue]
    /\ rowLock = [r \in Rows |-> NoClient]
    /\ valueLock = [v \in Values |-> NoClient]
    /\ rows = [r \in Rows |-> NoValue]
    /\ snapshot = [r \in Rows |-> NoValue]
    /\ snapshotTaken = FALSE
    /\ ingestPending = {}
    /\ normalIndex = {}
    /\ tempIndex = [p \in Pairs |-> "absent"]
    /\ tempOrder = [v \in Values |-> <<>>]
    /\ mergeSeen = {}
    /\ ddlRejected = FALSE

Publish(nextStage) ==
    /\ AllAcknowledged
    /\ ~ddlRejected
    /\ stage' = nextStage
    /\ UNCHANGED <<loaded, acknowledged, txnVersion, txnRow, txnValid,
                   txnPrepared, txnNewValue, rowLock, valueLock,
                   rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, ddlRejected>>

SyncNode(n) ==
    /\ loaded[n] < stage
    /\ loaded' = [loaded EXCEPT ![n] = stage]
    /\ UNCHANGED <<stage, acknowledged, txnVersion, txnRow, txnValid,
                   txnPrepared, txnNewValue, rowLock, valueLock,
                   rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, ddlRejected>>

\* MDL waits for old table users. Without MDL, a node reports its loaded
\* schema version without waiting for old transactions to finish.
AckNode(n) ==
    /\ acknowledged[n] < loaded[n]
    /\ (~EnableMDL \/ \A c \in NodeClients(n) :
           txnVersion[c] = NoTxn \/ txnVersion[c] >= loaded[n])
    /\ acknowledged' = [acknowledged EXCEPT ![n] = loaded[n]]
    /\ UNCHANGED <<stage, loaded, txnVersion, txnRow, txnValid,
                   txnPrepared, txnNewValue, rowLock, valueLock,
                   rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, ddlRejected>>

\* BeginTxn represents a first DML access. A unique write chooses its target
\* value here so an intervening same-key commit can conflict.
BeginTxn(c, r, v) ==
    /\ txnVersion[c] = NoTxn
    /\ v \in Values \cup {NoValue}
    /\ (UniqueIndex \/ v = NoValue)
    /\ (TxnMode = "optimistic" \/ rowLock[r] = NoClient)
    /\ txnVersion' = [txnVersion EXCEPT ![c] = loaded[c[1]]]
    /\ txnRow' = [txnRow EXCEPT ![c] = r]
    /\ txnValid' = [txnValid EXCEPT ![c] = TRUE]
    /\ txnPrepared' = txnPrepared
    /\ txnNewValue' = IF UniqueIndex
                       THEN [txnNewValue EXCEPT ![c] = v]
                       ELSE txnNewValue
    /\ rowLock' = IF TxnMode = "pessimistic"
                   THEN [rowLock EXCEPT ![r] = c] ELSE rowLock
    /\ UNCHANGED <<stage, loaded, acknowledged, rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, valueLock, ddlRejected>>

\* A read can pin an old schema before the transaction chooses a write. This
\* permits a Merging reader to write after another session loads Inapplicable.
BeginReadTxn(c) ==
    /\ AllowReadOnlyTxnStart /\ UniqueIndex
    /\ txnVersion[c] = NoTxn
    /\ txnVersion' = [txnVersion EXCEPT ![c] = loaded[c[1]]]
    /\ txnValid' = [txnValid EXCEPT ![c] = TRUE]
    /\ UNCHANGED <<stage, loaded, acknowledged, txnRow,
                   txnPrepared, txnNewValue, rowLock, valueLock, rows,
                   snapshot, snapshotTaken, ingestPending, normalIndex,
                   tempIndex, tempOrder, mergeSeen, ddlRejected>>

ChooseTxnWrite(c, r, v) ==
    /\ AllowReadOnlyTxnStart /\ UniqueIndex
    /\ txnVersion[c] # NoTxn /\ txnRow[c] = NoTxn
    /\ v \in Values \cup {NoValue}
    /\ (TxnMode = "optimistic" \/ rowLock[r] = NoClient)
    /\ txnRow' = [txnRow EXCEPT ![c] = r]
    /\ txnNewValue' = [txnNewValue EXCEPT ![c] = v]
    /\ rowLock' = IF TxnMode = "pessimistic"
                   THEN [rowLock EXCEPT ![r] = c] ELSE rowLock
    /\ UNCHANGED <<stage, loaded, acknowledged, txnVersion, txnValid,
                   txnPrepared, valueLock, rows, snapshot, snapshotTaken,
                   ingestPending, normalIndex, tempIndex, tempOrder, mergeSeen,
                   ddlRejected>>

AbortTxn(c) ==
    /\ txnVersion[c] # NoTxn
    /\ txnVersion' = [txnVersion EXCEPT ![c] = NoTxn]
    /\ txnRow' = [txnRow EXCEPT ![c] = NoTxn]
    /\ txnValid' = txnValid
    /\ txnPrepared' = [txnPrepared EXCEPT ![c] = FALSE]
    /\ txnNewValue' = [txnNewValue EXCEPT ![c] = NoValue]
    /\ rowLock' = IF TxnMode = "pessimistic" /\ txnRow[c] # NoTxn
                   THEN [rowLock EXCEPT ![txnRow[c]] = NoClient]
                   ELSE rowLock
    /\ valueLock' = ReleaseValue(c)
    /\ UNCHANGED <<stage, loaded, acknowledged, rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, ddlRejected>>

ApplyCommit(c, r, v) ==
    LET old == rows[r]
        ver == txnVersion[c]
        updated == IndexPut(IndexDelete(normalIndex, r, old), r, v)
    IN
    /\ ver # NoTxn
    /\ txnRow[c] = r
    /\ txnValid[c]
    /\ v \in Values \cup {NoValue}
    /\ v # old
    /\ rows' = [rows EXCEPT ![r] = v]
    /\ txnVersion' = [txnVersion EXCEPT ![c] = NoTxn]
    /\ txnRow' = [txnRow EXCEPT ![c] = NoTxn]
    /\ txnValid' = [d \in Clients |->
           IF d # c /\ txnVersion[d] # NoTxn /\
              (txnRow[d] = r \/
               (UniqueIndex /\ txnNewValue[d] # NoValue /\
                txnNewValue[d] \in {old, v}))
           THEN FALSE ELSE txnValid[d]]
    /\ txnPrepared' = [txnPrepared EXCEPT ![c] = FALSE]
    /\ txnNewValue' = [txnNewValue EXCEPT ![c] = NoValue]
    /\ rowLock' = IF TxnMode = "pessimistic"
                   THEN [rowLock EXCEPT ![r] = NoClient] ELSE rowLock
    /\ valueLock' = ReleaseValue(c)
    /\ IF ver = 1 THEN
           /\ normalIndex' = normalIndex
           /\ tempIndex' = TempWrite(tempIndex, r, old, "dDelete")
           /\ tempOrder' = TempOrderWrite(tempOrder, r, old)
       ELSE IF ver = 2 THEN
           /\ normalIndex' = normalIndex
           /\ tempIndex' = TempWrite(
                  TempWrite(tempIndex, r, old, WriteOnlyDeleteMark),
                  r, v, WriteOnlyAddMark)
           /\ tempOrder' = TempOrderWrite(
                  TempOrderWrite(tempOrder, r, old), r, v)
       ELSE IF ver = 3 THEN
           /\ normalIndex' = normalIndex
           /\ tempIndex' = TempWrite(
                  TempWrite(tempIndex, r, old, "bDelete"), r, v, "bAdd")
           /\ tempOrder' = TempOrderWrite(
                  TempOrderWrite(tempOrder, r, old), r, v)
       ELSE IF ver \in {4, 5} THEN
           /\ normalIndex' = updated
           /\ tempIndex' = TempWrite(
                  TempWrite(tempIndex, r, old, "mDelete"), r, v, "mAdd")
           /\ tempOrder' = TempOrderWrite(
                  TempOrderWrite(tempOrder, r, old), r, v)
       ELSE IF ver \in {6, 7} THEN
           /\ normalIndex' = updated
           /\ tempIndex' = tempIndex
           /\ tempOrder' = tempOrder
       ELSE
           /\ normalIndex' = normalIndex
           /\ tempIndex' = tempIndex
           /\ tempOrder' = tempOrder
    /\ UNCHANGED <<stage, loaded, acknowledged, snapshot, snapshotTaken,
                   ingestPending, mergeSeen, ddlRejected>>

\* The no-MDL schema checker rejects a table write once this node has loaded
\* a newer schema. An in-flight 1PC or async commit already passed that check.
CommitTxn(c, r, v) ==
    /\ CommitMode \in {"legacy", "1PC"}
    /\ ~txnPrepared[c]
    /\ (~UniqueIndex \/ v = txnNewValue[c])
    /\ SchemaCheckPass(c)
    /\ UniqueCandidate(c, v)
    /\ ApplyCommit(c, r, v)

\* For 1PC this represents a request in flight, not a second TiKV phase.
PrewriteTxn(c, r, v) ==
    /\ (CommitMode \in {"2PC", "1PC", "async"} \/
         (CommitMode = "legacy" /\ ~EnableMDL))
    /\ txnVersion[c] # NoTxn
    /\ ~txnPrepared[c]
    /\ txnRow[c] = r
    /\ (~UniqueIndex \/ v = txnNewValue[c])
    /\ txnValid[c]
    /\ SchemaCheckPass(c)
    /\ UniqueCandidate(c, v)
    /\ v \in Values \cup {NoValue}
    /\ v # rows[r]
    /\ txnPrepared' = [txnPrepared EXCEPT ![c] = TRUE]
    /\ txnNewValue' = [txnNewValue EXCEPT ![c] = v]
    /\ valueLock' = IF UniqueIndex /\ v # NoValue /\
                         txnVersion[c] >= 2
                     THEN [valueLock EXCEPT ![v] = c] ELSE valueLock
    /\ UNCHANGED <<stage, loaded, acknowledged, txnVersion, txnRow,
                   txnValid, rowLock, rows, snapshot, snapshotTaken, ingestPending,
                   normalIndex, tempIndex, tempOrder, mergeSeen, ddlRejected>>

FinishTxn(c) ==
    /\ txnPrepared[c]
    /\ (CommitMode # "2PC" \/ SchemaCheckPass(c))
    /\ (CommitMode # "2PC" \/
         UniqueCandidate(c, txnNewValue[c]))
    /\ ApplyCommit(c, txnRow[c], txnNewValue[c])

TakeSnapshot ==
    /\ stage = 3
    /\ ~ddlRejected
    /\ AllAcknowledged
    /\ ~snapshotTaken
    /\ (EnableMDL \/ SkipAsyncWindow \/ OldPreparedDrained(3))
    /\ snapshot' = rows
    /\ snapshotTaken' = TRUE
    /\ ingestPending' = Rows
    /\ UNCHANGED <<stage, loaded, acknowledged, txnVersion, txnRow,
                   txnValid, txnPrepared, txnNewValue, rowLock, valueLock, rows,
                   normalIndex, tempIndex, tempOrder, mergeSeen, ddlRejected>>

IngestRow(r) ==
    /\ stage = 3
    /\ ~ddlRejected
    /\ r \in ingestPending
    /\ (~UniqueIndex \/ SkipUniqueCheck \/ ~IngestConflict(r))
    /\ normalIndex' = IndexPut(normalIndex, r, snapshot[r])
    /\ ingestPending' = ingestPending \ {r}
    /\ UNCHANGED <<stage, loaded, acknowledged, txnVersion, txnRow,
                   txnValid, txnPrepared, txnNewValue, rowLock, valueLock, rows,
                   snapshot, snapshotTaken, tempIndex, tempOrder, mergeSeen, ddlRejected>>

RejectIngest(r) ==
    /\ stage = 3
    /\ ~ddlRejected
    /\ r \in ingestPending
    /\ UniqueIndex /\ ~SkipUniqueCheck /\ IngestConflict(r)
    /\ ddlRejected' = TRUE
    /\ UNCHANGED nonRejectVars

PublishReady ==
    /\ stage = 3
    /\ snapshotTaken
    /\ ingestPending = {}
    /\ Publish(4)

PublishMerging ==
    /\ stage = 4
    /\ ~ddlRejected
    /\ (SkipReadyBarrier \/ AllAcknowledged)
    /\ stage' = 5
    /\ UNCHANGED <<loaded, acknowledged, txnVersion, txnRow, txnValid,
                   txnPrepared, txnNewValue, rowLock, valueLock,
                   rows, snapshot,
                   snapshotTaken, ingestPending, normalIndex, tempIndex, tempOrder,
                   mergeSeen, ddlRejected>>

\* Both merge workers process all surviving b records of a physical key
\* atomically, including when the batch-size limit is one. A rejection
\* publishes none of the tentative writes. Keys with only d/m records stay.
MergeKeys == IF UniqueIndex THEN {(CHOOSE r \in Rows : TRUE)} \X Values ELSE Pairs
MergeKey(p) ==
    /\ stage = 5 /\ AllAcknowledged
    /\ ~ddlRejected
    /\ p \notin mergeSeen
    /\ (EnableMDL \/ SkipAsyncWindow \/ OldPreparedDrained(4))
    /\ LET batch == MergeBatch(p)
           key == KeyPairs(p)
       IN IF batch.conflict
          THEN /\ ddlRejected' = TRUE
               /\ UNCHANGED nonRejectVars
          ELSE /\ mergeSeen' = mergeSeen \cup key
               /\ normalIndex' = batch.result
               /\ tempOrder' = IF UniqueIndex /\ batch.retire
                               THEN [tempOrder EXCEPT ![p[2]] = <<>>]
                               ELSE tempOrder
               /\ tempIndex' = IF batch.retire
                               THEN [q \in Pairs |-> IF q \in key THEN "absent"
                                                     ELSE tempIndex[q]]
                               ELSE tempIndex
               /\ UNCHANGED <<stage, loaded, acknowledged, txnVersion, txnRow,
                              txnValid, txnPrepared, txnNewValue, rowLock, valueLock,
                              rows, snapshot, snapshotTaken, ingestPending, ddlRejected>>

PublishInapplicable ==
    /\ stage = 5
    /\ mergeSeen = Pairs
    /\ Publish(6)

PublishPublic ==
    /\ stage = 6
    /\ Publish(7)

Next ==
    \/ \E n \in Nodes : SyncNode(n) \/ AckNode(n)
    \/ \E c \in Clients : AbortTxn(c)
    \/ \E c \in Clients, r \in Rows, v \in Values \cup {NoValue} :
           BeginTxn(c, r, v)
    \/ \E c \in Clients : BeginReadTxn(c)
    \/ \E c \in Clients, r \in Rows, v \in Values \cup {NoValue} :
           ChooseTxnWrite(c, r, v)
    \/ \E c \in Clients, r \in Rows, v \in Values \cup {NoValue} :
           CommitTxn(c, r, v)
    \/ \E c \in Clients, r \in Rows, v \in Values \cup {NoValue} :
           PrewriteTxn(c, r, v)
    \/ \E c \in Clients : FinishTxn(c)
    \/ (stage \in {0, 1, 2} /\ Publish(stage + 1))
    \/ TakeSnapshot
    \/ \E r \in Rows : IngestRow(r)
    \/ \E r \in Rows : RejectIngest(r)
    \/ PublishReady \/ PublishMerging
    \/ \E p \in MergeKeys : MergeKey(p)
    \/ PublishInapplicable \/ PublishPublic

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ stage \in Stages
    /\ loaded \in [Nodes -> Stages]
    /\ acknowledged \in [Nodes -> Stages]
    /\ txnVersion \in [Clients -> Stages \cup {NoTxn}]
    /\ txnRow \in [Clients -> Rows \cup {NoTxn}]
    /\ txnValid \in [Clients -> BOOLEAN]
    /\ txnPrepared \in [Clients -> BOOLEAN]
    /\ txnNewValue \in [Clients -> Values \cup {NoValue}]
    /\ rowLock \in [Rows -> Clients \cup {NoClient}]
    /\ valueLock \in [Values -> Clients \cup {NoClient}]
    /\ rows \in [Rows -> Values \cup {NoValue}]
    /\ snapshot \in [Rows -> Values \cup {NoValue}]
    /\ snapshotTaken \in BOOLEAN
    /\ ingestPending \subseteq Rows
    /\ normalIndex \subseteq Pairs
    /\ tempIndex \in [Pairs -> {"absent", "dAdd", "dDelete", "bAdd",
                               "bDelete", "mAdd", "mDelete"}]
    /\ \A v \in Values : tempOrder[v] \in Seq(Rows)
    /\ mergeSeen \subseteq Pairs
    /\ ddlRejected \in BOOLEAN

TwoVersionWindow ==
    \A n \in Nodes :
       /\ acknowledged[n] <= loaded[n]
       /\ loaded[n] <= stage
       /\ stage - acknowledged[n] <= 1

FinishedIndexCorrect == stage < 6 \/ normalIndex = ExpectedIndex
IngestBeforeMerge == stage < 4 \/ (snapshotTaken /\ ingestPending = {})
NoDuplicateRows ==
    \A r1, r2 \in Rows :
        r1 = r2 \/ rows[r1] = NoValue \/ rows[r1] # rows[r2]
SuccessHasNoDuplicates == stage < 6 \/ NoDuplicateRows
\* Inserts written before double-write still supply the duplicate handle unless
\* a d marker is read by a ReadyToMerge/Merging schema. The historical switch
\* also lets retained d/m inserts win after the normal key has changed.
CurrentTempInsertWins ==
    UniqueIndex =>
      \A p \in Pairs :
        (LatestTemp(p[2]) = p /\ TempLive(p[1], p[2])) =>
          \A ver \in {2, 3, 4, 5} :
            TempInsertVisible(ver, p[1], p[2]) =>
              VisibleOwners(ver, p[2]) = {p[1]}
\* The normal owner may be absent or different from a retained insert's handle.
\* This checks the lookup contract independently of the row-based SQL oracles.
CurrentMergeInsertUsesNormalOwner ==
    (UniqueIndex /\ ~PreFixRetainedTempInsertLookup) =>
      \A p \in Pairs, ver \in {2, 3, 4, 5} :
        (LatestTemp(p[2]) = p /\ TempLive(p[1], p[2]) /\
         NormalKeyIsCurrent(ver, tempIndex[p])) =>
          VisibleOwners(ver, p[2]) = {r \in Rows : <<r, p[2]>> \in normalIndex}
\* A delete for another handle first consults the owner's latest retained entry.
\* Without a suppressing owner delete, the existing row check remains required.
DifferentHandleDeleteChecksRow ==
    UniqueIndex =>
      \A p \in Pairs :
        (LatestTemp(p[2]) = p /\
         tempIndex[p] \in {"dDelete", "bDelete", "mDelete"}) =>
          \A r \in Rows \ {p[1]}, ver \in {2, 3, 4, 5} :
            NormalLive(ver, r, p[2]) <=>
              (<<r, p[2]>> \in normalIndex /\
               ~OwnerHistoryDeletesNormal(ver, r, p[2]) /\ rows[r] # NoValue)
\* A successful merge retires the entire key if any b record survived.
\* Observe the transition through mergeSeen independently of MergeBatch.
BadUniqueTempKeyRetirement ==
    UniqueIndex /\ stage = 5 /\
    \E p \in mergeSeen' \ mergeSeen :
        Replayable(p) /\ (tempOrder'[p[2]] # <<>> \/
            \E q \in KeyPairs(p) : tempIndex'[q] # "absent")
WholeUniqueTempKeyRetired == [][~BadUniqueTempKeyRetirement]_vars
\* A Merging transaction can still read after Inapplicable is published.
\* A retained pre-reorg delete must not hide a later live normal key from it.
MergingReaderSeesReinsert ==
    \A c \in Clients :
        txnVersion[c] \notin {4, 5} \/ txnRow[c] # NoTxn \/
        ~txnValid[c] \/ stage < 6 \/
        \A r \in Rows, v \in Values :
            rows[r] # v \/ snapshot[r] = v \/
            CurrentTemp(r, v) # "dDelete" \/
            <<r, v>> \notin normalIndex \/
            NormalLive(txnVersion[c], r, v)
\* A row reinserted after the snapshot must not coexist with another row using
\* its unique value while the old pre-reorg delete remains in the temp index.
ReinsertedDDeleteNoDuplicates ==
    stage < 6 \/
    \A r \in Rows, v \in Values :
        snapshot[r] = v \/ rows[r] # v \/
        tempIndex[<<r, v>>] # "dDelete" \/
        \A q \in Rows \ {r} : rows[q] # v
NoDDLRejection == ~ddlRejected
NoMergeRejection == ~(ddlRejected /\ stage = 5)
NormalIndexUnique ==
    \A v \in Values : Cardinality({r \in Rows : <<r, v>> \in normalIndex}) <= 1
PessimisticLockHeld ==
    \A c \in Clients :
        IF TxnMode = "pessimistic" /\ txnRow[c] # NoTxn
        THEN rowLock[txnRow[c]] = c ELSE TRUE
UniqueReservationHeld ==
    \A c \in Clients :
        IF UniqueIndex /\ txnPrepared[c] /\ txnNewValue[c] # NoValue
           /\ txnVersion[c] >= 2
        THEN valueLock[txnNewValue[c]] = c ELSE TRUE
\* Deliberately false in the witness configuration once every session is active.
SomeClientIdle == \E c \in Clients : txnVersion[c] = NoTxn

=============================================================================
