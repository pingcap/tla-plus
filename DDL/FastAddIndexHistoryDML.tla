------------------- MODULE FastAddIndexHistoryDML -------------------
EXTENDS FastAddIndexLookup

\* Bounded, source-reachable schedules for ONE physical local unique index key
\* (value 1). Handles are 1..3; row value 0 means absent, not SQL NULL. Value 2
\* distinguishes a live row that no longer owns this key. Its separate index
\* key is omitted; the one UPDATE to 2 has no competing value-2 owner.
\*
\* Every temporary history starts empty and is built by accepted source DML.
\* Snapshot capture and import are explicit. This is a safety check of the
\* listed schedules, not exhaustive DDL scheduling or an MVCC/locking proof.
\* The old reader pins Merging before merge, then refreshes one coherent
\* current read after the Inapplicable writer deletes/reuses the value. No
\* writer runs after that refresh. The separate DELETE cases probe in Ready.
\*
\* Source: tables/index.go GenTempIdxKeyByState, index.create, index.Delete,
\* FetchDuplicatedHandleForTempIndexKey; tablecodec.TempIndexValue;
\* ddl/index_merge_tmp.go fetchTempIndexVals, batchCheckTemporaryUniqueKey,
\* checkTempIndexKey, BackfillData. FixedLookup selects retained-INSERT and
\* prior-owner DELETE lookup fixes; FALSE preserves historical controls.
CONSTANTS HistoryCase, ReuseValue, FixedLookup

HistoryCases == {"dOnlyInsert", "mOnlyInsert", "dThenB", "bThenM",
    "bOverwrittenByMInsert", "bOverwrittenByMDelete", "skippedBDelete",
    "bDeleteThenInsert", "bMixedDeletes", "differentHandleMoved",
    "differentHandleMissing"}
ASSUME /\ HistoryCase \in HistoryCases
       /\ ReuseValue \in BOOLEAN
       /\ FixedLookup \in BOOLEAN

Handles == {1, 2, 3}
Values == {1, 2}
EmptyRows == [h \in Handles |-> 0]
RowsWith(h, value) == [r \in Handles |-> IF r = h THEN value ELSE 0]
Owners(rowValues) == {h \in Handles : rowValues[h] = 1}
RowOwner(rowValues) ==
    IF Owners(rowValues) = {} THEN 0 ELSE CHOOSE h \in Owners(rowValues): TRUE
OwnerSet(owner) == IF owner = 0 THEN {} ELSE {owner}
PreMergeDeleteCase ==
    HistoryCase \in {"differentHandleMoved", "differentHandleMissing"}

\* Before ADD UNIQUE INDEX, duplicate values are legal. skippedBDelete follows
\* TestAddIndexMergeSkippedDeleteHandleReuse: delete row 1 under Running BEFORE
\* the first snapshot, so the snapshot contains only row 2 and is unique.
InitialRows ==
    CASE HistoryCase = "skippedBDelete" ->
            [h \in Handles |-> IF h \in {1, 2} THEN 1 ELSE 0]
      [] HistoryCase \in {"dOnlyInsert", "mOnlyInsert",
                          "bOverwrittenByMDelete"} -> EmptyRows
      [] OTHER -> RowsWith(1, 1)

Op(kind, handle) == [kind |-> kind, handle |-> handle]
EnterRunning == Op("running", 0)
CaptureSnapshot == Op("snapshot", 0)
ImportSnapshot == Op("import", 0)
EnterReady == Op("ready", 0)
RunningSnapshot == <<EnterRunning, CaptureSnapshot, ImportSnapshot>>

BuildSchedule ==
    CASE HistoryCase = "dOnlyInsert" ->
            <<Op("insert", 1)>> \o RunningSnapshot \o <<EnterReady>>
      [] HistoryCase = "mOnlyInsert" ->
            RunningSnapshot \o <<EnterReady, Op("insert", 1)>>
      [] HistoryCase = "dThenB" ->
            <<Op("delete", 1)>> \o RunningSnapshot \o
            <<Op("insert", 2), EnterReady>>
      [] HistoryCase = "bThenM" ->
            RunningSnapshot \o
            <<Op("delete", 1), EnterReady, Op("insert", 2)>>
      [] HistoryCase = "bOverwrittenByMInsert" ->
            RunningSnapshot \o
            <<Op("delete", 1), EnterReady, Op("insert", 1)>>
      [] HistoryCase = "bOverwrittenByMDelete" ->
            RunningSnapshot \o
            <<Op("insert", 1), EnterReady, Op("delete", 1)>>
      [] HistoryCase = "skippedBDelete" ->
            <<EnterRunning, Op("delete", 1), CaptureSnapshot,
              ImportSnapshot, EnterReady>>
      [] HistoryCase = "bDeleteThenInsert" ->
            RunningSnapshot \o
            <<Op("delete", 1), Op("insert", 2), EnterReady>>
      [] HistoryCase = "bMixedDeletes" ->
            RunningSnapshot \o
            <<Op("delete", 1), Op("insert", 2), Op("delete", 2),
              Op("insert", 1), Op("delete", 1), Op("insert", 3), EnterReady>>
      [] OTHER ->
            RunningSnapshot \o
            <<Op(IF HistoryCase = "differentHandleMoved" THEN "move"
                 ELSE "delete", 1), Op("insert", 2), EnterReady,
              Op("delete", 2)>>

FinishSchedule ==
    IF PreMergeDeleteCase
    THEN <<Op("seal", 0), Op("pin", 0), Op("refresh", 0), Op("lookup", 0)>>
    ELSE <<Op("seal", 0), Op("merging", 0), Op("pin", 0), Op("merge", 0),
           Op("publish", 0), Op("delete-current", 0), Op("reuse", 0),
           Op("refresh", 0), Op("lookup", 0)>>
Schedule == BuildSchedule \o FinishSchedule

\* Expected histories are assertions about actions above, never initial data.
ExpectedHistory ==
    CASE HistoryCase = "dOnlyInsert" -> <<Entry("insert", 1, "d")>>
      [] HistoryCase = "mOnlyInsert" -> <<Entry("insert", 1, "m")>>
      [] HistoryCase = "dThenB" ->
            <<Entry("delete", 1, "d"), Entry("insert", 2, "b")>>
      [] HistoryCase = "bThenM" ->
            <<Entry("delete", 1, "b"), Entry("insert", 2, "m")>>
      [] HistoryCase = "bOverwrittenByMInsert" ->
            <<Entry("delete", 1, "b"), Entry("insert", 1, "m")>>
      [] HistoryCase = "bOverwrittenByMDelete" ->
            <<Entry("insert", 1, "b"), Entry("delete", 1, "m")>>
      [] HistoryCase = "skippedBDelete" -> <<Entry("delete", 1, "b")>>
      [] HistoryCase = "bDeleteThenInsert" ->
            <<Entry("delete", 1, "b"), Entry("insert", 2, "b")>>
      [] HistoryCase = "bMixedDeletes" ->
            <<Entry("delete", 1, "b"), Entry("insert", 2, "b"),
              Entry("delete", 2, "b"), Entry("insert", 1, "b"),
              Entry("delete", 1, "b"), Entry("insert", 3, "b")>>
      [] OTHER ->
            <<Entry("delete", 1, "b"), Entry("insert", 2, "b"),
              Entry("delete", 2, "m")>>
ExpectedFiltered ==
    CASE HistoryCase = "bOverwrittenByMInsert" -> <<Entry("insert", 1, "m")>>
      [] HistoryCase = "bOverwrittenByMDelete" -> <<Entry("delete", 1, "m")>>
      [] HistoryCase = "bMixedDeletes" ->
            <<Entry("delete", 2, "b"), Entry("delete", 1, "b"),
              Entry("insert", 3, "b")>>
      [] PreMergeDeleteCase ->
            <<Entry("delete", 1, "b"), Entry("delete", 2, "m")>>
      [] OTHER -> ExpectedHistory
ExpectedBuiltRows ==
    CASE HistoryCase \in {"dOnlyInsert", "mOnlyInsert",
                          "bOverwrittenByMInsert"} -> RowsWith(1, 1)
      [] HistoryCase \in {"dThenB", "bThenM", "skippedBDelete",
                          "bDeleteThenInsert"} -> RowsWith(2, 1)
      [] HistoryCase = "bMixedDeletes" -> RowsWith(3, 1)
      [] HistoryCase = "differentHandleMoved" -> RowsWith(1, 2)
      [] OTHER -> EmptyRows
ExpectedBuiltNormal ==
    CASE HistoryCase \in {"dThenB", "bOverwrittenByMDelete"} -> 0
      [] HistoryCase \in {"bThenM", "skippedBDelete"} -> 2
      [] OTHER -> 1

\* Keep the duplicate-check map separate from the subsequently applied writes.
\* In particular, an unmatched delete with an absent origin row is applied,
\* but checkTempIndexKey returns matchDelete=false: its map owner remains.
CheckRecord(owner, record, rowValues) ==
    IF record.kind = "insert"
    THEN [owner |-> IF owner = 0 THEN record.handle ELSE owner,
          skip |-> owner # 0,
          rejected |-> owner # 0 /\ owner # record.handle]
    ELSE [owner |-> IF owner = record.handle THEN 0 ELSE owner,
          skip |-> owner # 0 /\ owner # record.handle /\ rowValues[owner] # 0,
          rejected |-> FALSE]

RECURSIVE CheckBatch(_, _, _)
CheckBatch(records, owner, rowValues) ==
    IF Len(records) = 0
    THEN [owners |-> <<owner>>, skips |-> <<>>, rejected |-> FALSE]
    ELSE LET checked == CheckRecord(owner, Head(records), rowValues)
         IN IF checked.rejected
            THEN [owners |-> <<owner, checked.owner>>,
                  skips |-> <<checked.skip>>, rejected |-> TRUE]
            ELSE LET rest == CheckBatch(Tail(records), checked.owner, rowValues)
                 IN [owners |-> <<owner>> \o rest.owners,
                     skips |-> <<checked.skip>> \o rest.skips,
                     rejected |-> rest.rejected]

RECURSIVE ApplyBatch(_, _, _)
ApplyBatch(records, skips, owner) ==
    IF Len(records) = 0 THEN <<owner>>
    ELSE LET nextOwner == IF Head(skips) THEN owner
                          ELSE IF Head(records).kind = "insert"
                               THEN Head(records).handle ELSE 0
         IN <<owner>> \o ApplyBatch(Tail(records), Tail(skips), nextOwner)

ExpectedReplay ==
    CASE HistoryCase = "dThenB" -> <<Entry("insert", 2, "b")>>
      [] HistoryCase \in {"bThenM", "skippedBDelete"} ->
            <<Entry("delete", 1, "b")>>
      [] HistoryCase \in {"bDeleteThenInsert", "bMixedDeletes"} -> ExpectedFiltered
      [] OTHER -> <<>>
ExpectedSkips ==
    CASE HistoryCase \in {"bThenM", "skippedBDelete"} -> <<TRUE>>
      [] HistoryCase = "dThenB" -> <<FALSE>>
      [] HistoryCase = "bDeleteThenInsert" -> <<FALSE, FALSE>>
      [] HistoryCase = "bMixedDeletes" -> <<FALSE, FALSE, FALSE>>
      [] OTHER -> <<>>
ExpectedCheckOwners ==
    CASE HistoryCase = "dThenB" -> <<0, 2>>
      [] HistoryCase \in {"bThenM", "skippedBDelete"} -> <<2, 2>>
      [] HistoryCase = "bDeleteThenInsert" -> <<1, 0, 2>>
      [] HistoryCase = "bMixedDeletes" -> <<1, 1, 0, 3>>
      [] OTHER -> <<ExpectedBuiltNormal>>
ExpectedWriteOwners ==
    IF HistoryCase = "bMixedDeletes" THEN <<1, 0, 0, 3>>
    ELSE ExpectedCheckOwners

VARIABLE st
vars == <<st>>
Init == st = [pc |-> 1, phase |-> "WriteOnly", rows |-> InitialRows,
    normal |-> 0, history |-> <<>>, epoch |-> 0,
    snapshot |-> EmptyRows, captured |-> FALSE, imported |-> FALSE,
    importedOwner |-> 0, readerPhase |-> "none", built |-> FALSE,
    builtHistory |-> <<>>, builtRows |-> EmptyRows, builtNormal |-> 0,
    merge |-> [status |-> "pending", filtered |-> <<>>, replay |-> <<>>,
               skips |-> <<>>, checkOwners |-> <<>>, writeOwners |-> <<>>],
    postDelete |-> FALSE, deletedHandle |-> 0, rowsAfterDelete |-> EmptyRows,
    reuseVisited |-> FALSE, reusedHandle |-> 0,
    read |-> [ready |-> FALSE, normal |-> 0, history |-> <<>>,
              rows |-> EmptyRows, epoch |-> 0],
    lookup |-> [done |-> FALSE, owner |-> 0]]
CurrentOp == IF st.pc <= Len(Schedule) THEN Schedule[st.pc] ELSE Op("done", 0)
Marker == IF st.phase = "WriteOnly" THEN "d"
          ELSE IF st.phase = "Running" THEN "b" ELSE "m"

Insert ==
    /\ CurrentOp.kind = "insert"
    /\ st.phase \in {"WriteOnly", "Running", "Ready"}
    /\ LET h == CurrentOp.handle
       IN /\ st.rows[h] = 0
          /\ DuplicateOwner(st.normal, st.history, st.rows, Marker, FixedLookup) = 0
          /\ st' = [st EXCEPT !.pc = @ + 1, !.rows[h] = 1,
                !.normal = IF st.phase = "Ready" THEN h ELSE @,
                !.history = Append(@, Entry("insert", h, Marker)), !.epoch = @ + 1]

DeleteOrMove ==
    /\ CurrentOp.kind \in {"delete", "move"}
    /\ st.phase \in {"WriteOnly", "Running", "Ready"}
    /\ LET h == CurrentOp.handle
       IN /\ st.rows[h] = 1
          /\ (CurrentOp.kind = "move" => \A r \in Handles: st.rows[r] # 2)
          /\ st' = [st EXCEPT !.pc = @ + 1,
                !.rows[h] = IF CurrentOp.kind = "move" THEN 2 ELSE 0,
                !.normal = IF st.phase = "Ready" /\ st.normal = h THEN 0 ELSE @,
                !.history = Append(@, Entry("delete", h, Marker)), !.epoch = @ + 1]

StartRunning ==
    /\ CurrentOp.kind = "running" /\ st.phase = "WriteOnly"
    /\ st' = [st EXCEPT !.pc = @ + 1, !.phase = "Running"]
TakeSnapshot ==
    /\ CurrentOp.kind = "snapshot" /\ st.phase = "Running" /\ ~st.captured
    /\ Cardinality(Owners(st.rows)) <= 1
    /\ st' = [st EXCEPT !.pc = @ + 1, !.snapshot = st.rows, !.captured = TRUE]
IngestSnapshot ==
    /\ CurrentOp.kind = "import" /\ st.phase = "Running"
    /\ st.captured /\ ~st.imported
    /\ st' = [st EXCEPT !.pc = @ + 1, !.normal = RowOwner(st.snapshot),
          !.importedOwner = RowOwner(st.snapshot), !.imported = TRUE, !.epoch = @ + 1]
StartReady ==
    /\ CurrentOp.kind = "ready" /\ st.phase = "Running" /\ st.imported
    /\ st' = [st EXCEPT !.pc = @ + 1, !.phase = "Ready"]
SealHistory ==
    /\ CurrentOp.kind = "seal" /\ st.phase = "Ready" /\ ~st.built
    /\ st' = [st EXCEPT !.pc = @ + 1, !.built = TRUE,
          !.builtHistory = st.history, !.builtRows = st.rows, !.builtNormal = st.normal]
StartMerging ==
    /\ CurrentOp.kind = "merging" /\ st.phase = "Ready" /\ st.built
    /\ st' = [st EXCEPT !.pc = @ + 1, !.phase = "Merging"]
PinReader ==
    /\ CurrentOp.kind = "pin" /\ st.readerPhase = "none"
    /\ st.phase = IF PreMergeDeleteCase THEN "Ready" ELSE "Merging"
    /\ st' = [st EXCEPT !.pc = @ + 1, !.readerPhase = st.phase]

\* Filter the complete physical key before selecting b records. The batch
\* duplicate check precedes every write. An accepted batch retires the WHOLE
\* key iff at least one b record survives, even when every replay is skipped.
Merge ==
    /\ CurrentOp.kind = "merge" /\ st.phase = "Merging"
    /\ st.built /\ st.merge.status = "pending" /\ st.readerPhase = "Merging"
    /\ LET filtered == FilterHistory(st.history)
           replay == SelectSeq(filtered, LAMBDA record: record.marker = "b")
           checked == CheckBatch(replay, st.normal, st.rows)
           applied == IF checked.rejected THEN <<>>
                      ELSE ApplyBatch(replay, checked.skips, st.normal)
       IN st' = [st EXCEPT !.pc = @ + 1,
            !.normal = IF checked.rejected THEN @ ELSE applied[Len(applied)],
            !.history = IF ~checked.rejected /\ Len(replay) > 0 THEN <<>> ELSE @,
            !.epoch = IF checked.rejected THEN @ ELSE @ + 1,
            !.merge = [status |-> IF checked.rejected THEN "rejected" ELSE "committed",
                filtered |-> filtered, replay |-> replay, skips |-> checked.skips,
                checkOwners |-> checked.owners, writeOwners |-> applied]]
Publish ==
    /\ CurrentOp.kind = "publish" /\ st.phase = "Merging"
    /\ st.merge.status = "committed"
    /\ st' = [st EXCEPT !.pc = @ + 1, !.phase = "Inapplicable"]

\* Inapplicable DML uses only the normal index. The absent-owner schedule
\* explicitly observes absence when the m-delete already removed the row.
DeleteCurrent ==
    /\ CurrentOp.kind = "delete-current" /\ st.phase = "Inapplicable"
    /\ Cardinality(Owners(st.rows)) <= 1
    /\ LET absent == [h \in Handles |-> IF st.rows[h] = 1 THEN 0 ELSE st.rows[h]]
       IN st' = [st EXCEPT !.pc = @ + 1, !.normal = 0, !.rows = absent,
            !.postDelete = TRUE, !.deletedHandle = RowOwner(st.rows),
            !.rowsAfterDelete = absent, !.epoch = @ + 1]
Reuse ==
    /\ CurrentOp.kind = "reuse" /\ st.phase = "Inapplicable" /\ st.postDelete
    /\ Owners(st.rows) = {} /\ st.normal = 0
    /\ IF ReuseValue
       THEN \E h \in {1, 3}:
            /\ st.rows[h] = 0
            /\ st' = [st EXCEPT !.pc = @ + 1, !.rows[h] = 1, !.normal = h,
                  !.reuseVisited = TRUE, !.reusedHandle = h, !.epoch = @ + 1]
       ELSE st' = [st EXCEPT !.pc = @ + 1, !.reuseVisited = TRUE]
Refresh ==
    /\ CurrentOp.kind = "refresh" /\ st.readerPhase # "none"
    /\ st' = [st EXCEPT !.pc = @ + 1,
          !.read = [ready |-> TRUE, normal |-> st.normal, history |-> st.history,
                    rows |-> st.rows, epoch |-> st.epoch]]
Lookup ==
    /\ CurrentOp.kind = "lookup" /\ st.read.ready
    /\ st' = [st EXCEPT !.pc = @ + 1,
          !.lookup = [done |-> TRUE,
            owner |-> DuplicateOwner(st.read.normal, st.read.history,
                                     st.read.rows, "m", FixedLookup)]]

Next == Insert \/ DeleteOrMove \/ StartRunning \/ TakeSnapshot \/ IngestSnapshot \/
        StartReady \/ SealHistory \/ StartMerging \/ PinReader \/ Merge \/ Publish \/
        DeleteCurrent \/ Reuse \/ Refresh \/ Lookup
Spec == Init /\ [][Next]_vars

EntryType == [kind: {"insert", "delete"}, handle: Handles, marker: {"d", "b", "m"}]
TypeOK ==
    /\ st.pc \in 1..(Len(Schedule) + 1)
    /\ st.phase \in {"WriteOnly", "Running", "Ready", "Merging", "Inapplicable"}
    /\ st.rows \in [Handles -> Values \cup {0}]
    /\ st.normal \in Handles \cup {0}
    /\ st.history \in Seq(EntryType)
    /\ st.snapshot \in [Handles -> Values \cup {0}]
    /\ st.builtRows \in [Handles -> Values \cup {0}]
    /\ st.builtHistory \in Seq(EntryType)
    /\ st.epoch \in Nat
    /\ st.merge.status \in {"pending", "committed", "rejected"}
    /\ st.merge.filtered \in Seq(EntryType) /\ st.merge.replay \in Seq(EntryType)
    /\ st.merge.skips \in Seq(BOOLEAN)
    /\ st.merge.checkOwners \in Seq(Handles \cup {0})
    /\ st.merge.writeOwners \in Seq(Handles \cup {0})
    /\ st.reusedHandle \in {0, 1, 3} /\ st.deletedHandle \in Handles \cup {0}
    /\ st.read.rows \in [Handles -> Values \cup {0}]
    /\ st.read.normal \in Handles \cup {0} /\ st.read.history \in Seq(EntryType)
    /\ st.lookup.owner \in Handles \cup {0}
SnapshotConsistent ==
    /\ (st.captured => Cardinality(Owners(st.snapshot)) <= 1)
    /\ (st.imported => st.captured /\ st.importedOwner = RowOwner(st.snapshot))
BuiltHistoryMatchesScenario ==
    st.built => /\ st.builtHistory = ExpectedHistory
                /\ st.builtRows = ExpectedBuiltRows
                /\ st.builtNormal = ExpectedBuiltNormal
FilteredReplayMatchesScenario ==
    st.merge.status # "pending" =>
        /\ st.merge.filtered = ExpectedFiltered
        /\ st.merge.replay = ExpectedReplay
        /\ st.merge.skips = ExpectedSkips
        /\ st.merge.checkOwners = ExpectedCheckOwners
        /\ st.merge.writeOwners = ExpectedWriteOwners
MergedOwnerMatchesRows ==
    st.merge.status = "committed" =>
        /\ Cardinality(Owners(st.rows)) <= 1
        /\ OwnerSet(st.normal) = Owners(st.rows)
PhysicalKeyCleanupCorrect ==
    st.merge.status = "committed" =>
        st.history = IF Len(st.merge.replay) > 0 THEN <<>> ELSE st.builtHistory
RejectedMergeUnchanged ==
    st.merge.status = "rejected" =>
        /\ st.phase = "Merging"
        /\ st.normal = st.builtNormal /\ st.rows = st.builtRows
        /\ st.history = st.builtHistory
ReaderSchemaPinned ==
    st.readerPhase # "none" =>
        st.readerPhase = IF PreMergeDeleteCase THEN "Ready" ELSE "Merging"
CurrentReadCoherent ==
    /\ (st.read.ready =>
          /\ st.read.rows = st.rows /\ st.read.normal = st.normal
          /\ st.read.history = st.history /\ st.read.epoch = st.epoch)
    /\ (st.lookup.done => st.read.ready)

NoFalseDuplicateAfterMerge ==
    (st.lookup.done /\ ~PreMergeDeleteCase /\ Owners(st.read.rows) = {}) =>
        st.lookup.owner = 0
CurrentOwnerReturnedAfterMerge ==
    (st.lookup.done /\ ~PreMergeDeleteCase /\ Owners(st.read.rows) # {}) =>
        OwnerSet(st.lookup.owner) = Owners(st.read.rows)
DifferentHandleDeleteOwnerCorrect ==
    (st.lookup.done /\ PreMergeDeleteCase) =>
        OwnerSet(st.lookup.owner) = Owners(st.read.rows)

\* Coverage checks require construction, the complete merge/DML schedule and
\* a refreshed final lookup. skippedBDelete additionally reaches SAME-handle
\* reuse: without retiring bDelete(1), the old Merging reader would miss it.
ScenarioReached ==
    /\ st.pc = Len(Schedule) + 1 /\ st.captured /\ st.imported /\ st.built
    /\ st.builtHistory = ExpectedHistory /\ st.builtRows = ExpectedBuiltRows
    /\ st.read.ready /\ st.lookup.done /\ st.read.epoch = st.epoch
    /\ IF PreMergeDeleteCase
       THEN /\ st.phase = "Ready" /\ st.readerPhase = "Ready"
            /\ st.merge.status = "pending"
            /\ st.read.rows = ExpectedBuiltRows /\ st.read.normal = 1
            /\ st.read.history = ExpectedHistory
       ELSE /\ st.phase = "Inapplicable" /\ st.readerPhase = "Merging"
            /\ st.merge.status = "committed"
            /\ st.merge.filtered = ExpectedFiltered /\ st.merge.replay = ExpectedReplay
            /\ st.merge.skips = ExpectedSkips
            /\ st.postDelete /\ Owners(st.rowsAfterDelete) = {} /\ st.reuseVisited
            /\ IF ReuseValue
               THEN /\ st.reusedHandle \in {1, 3}
                    /\ Owners(st.read.rows) = {st.reusedHandle}
                    /\ (HistoryCase = "skippedBDelete" => st.reusedHandle = 1)
               ELSE /\ st.reusedHandle = 0 /\ Owners(st.read.rows) = {}
NoScenarioReached == ~ScenarioReached
=============================================================================
