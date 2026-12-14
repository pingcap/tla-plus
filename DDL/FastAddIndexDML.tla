-------------------------- MODULE FastAddIndexDML --------------------------
EXTENDS Integers, TLC

\* One unique index on b, with rows identified by primary keys 1, 2, and 3.
\* The row map and normal index are durable. pendingOp is an old transaction's
\* statement result, which becomes durable only in CommitOld.
CONSTANTS DMLMode, HistoricalLookup
ASSUME /\ DMLMode \in {"plain", "ignore", "ondup", "replace"}
       /\ HistoricalLookup \in BOOLEAN

Handles == {1, 2, 3}
Values == {1, 2, 3}
None == 0
BaseRows == [h \in Handles |-> IF h = 3 THEN None ELSE h]
ReinsertedRows == BaseRows

VARIABLES phase, rows, normalOwner, tempKind, tempHandle,
          oldSchema, oldTxn, stmtResult, pendingOp
vars == <<phase, rows, normalOwner, tempKind, tempHandle,
          oldSchema, oldTxn, stmtResult, pendingOp>>

Init ==
    /\ phase = "chooseEarly"
    /\ rows = BaseRows
    /\ normalOwner = [v \in Values |-> None]
    /\ tempKind = "absent"
    /\ tempHandle = None
    /\ oldSchema = "none"
    /\ oldTxn = "idle"
    /\ stmtResult = "none"
    /\ pendingOp = "none"

SelectEarly(s) ==
    /\ phase = "chooseEarly"
    /\ s \in {"deleteOnly", "writeOnly"}
    /\ phase' = s
    /\ UNCHANGED <<rows, normalOwner, tempKind, tempHandle,
                   oldSchema, oldTxn, stmtResult, pendingOp>>

\* A pre-reorg delete writes a d tombstone but no normal-index deletion.
EarlyDelete ==
    /\ phase \in {"deleteOnly", "writeOnly"}
    /\ rows' = [rows EXCEPT ![1] = None]
    /\ tempKind' = "dDelete"
    /\ tempHandle' = 1
    /\ phase' = "running"
    /\ UNCHANGED <<normalOwner, oldSchema, oldTxn, stmtResult, pendingOp>>

\* Backfill sees row 2 only. Merge skips d entries and leaves the marker.
Backfill ==
    /\ phase = "running"
    /\ normalOwner' = [normalOwner EXCEPT ![2] = 2]
    /\ phase' = "readyToMerge"
    /\ UNCHANGED <<rows, tempKind, tempHandle,
                   oldSchema, oldTxn, stmtResult, pendingOp>>

EnterMerging ==
    /\ phase = "readyToMerge"
    /\ phase' = "merging"
    /\ UNCHANGED <<rows, normalOwner, tempKind, tempHandle,
                   oldSchema, oldTxn, stmtResult, pendingOp>>

\* The old pessimistic transaction starts with a read, pinning Merging.
BeginOld ==
    /\ phase = "merging" /\ oldTxn = "idle"
    /\ oldSchema' = "merging"
    /\ oldTxn' = "open"
    /\ UNCHANGED <<phase, rows, normalOwner, tempKind, tempHandle,
                   stmtResult, pendingOp>>

StopDoubleWrite ==
    /\ phase = "merging" /\ oldTxn = "open"
    /\ phase' = "inapplicable"
    /\ UNCHANGED <<rows, normalOwner, tempKind, tempHandle,
                   oldSchema, oldTxn, stmtResult, pendingOp>>

\* The newer schema restores the same handle to the normal index only.
NewReinsert ==
    /\ phase = "inapplicable" /\ rows[1] = None
    /\ rows' = [rows EXCEPT ![1] = 1]
    /\ normalOwner' = [normalOwner EXCEPT ![1] = 1]
    /\ phase' = "reinserted"
    /\ UNCHANGED <<tempKind, tempHandle, oldSchema, oldTxn,
                   stmtResult, pendingOp>>

\* A Merging reader trusts a same-handle d tombstone as evidence that the
\* restored normal key is live. The historical lookup hid this key.
DuplicateHandle(readerPhase) ==
    IF tempKind = "dDelete" /\ tempHandle = normalOwner[1]
       THEN IF readerPhase = "merging" /\ ~HistoricalLookup
            THEN normalOwner[1] ELSE None
       ELSE normalOwner[1]

\* Current INSERT IGNORE resolves the temporary key's duplicate handle before
\* discarding a row, like ON DUPLICATE KEY UPDATE and REPLACE. Historical IGNORE
\* only tested raw key existence. This schedule has a live owner in both modes.
OldDML ==
    /\ phase = "reinserted" /\ oldTxn = "open"
    /\ oldSchema = "merging" /\ stmtResult = "none"
    /\ LET duplicate == DuplicateHandle(oldSchema) # None
           ignored == DMLMode = "ignore" /\
                        (IF HistoricalLookup THEN tempKind # "absent" ELSE duplicate)
       IN /\ stmtResult' = IF DMLMode = "plain" /\ duplicate
                             THEN "duplicate" ELSE "success"
          /\ pendingOp' = IF ignored THEN "none"
                           ELSE IF duplicate
                             THEN CASE DMLMode = "plain" -> "none"
                                     [] DMLMode = "ondup" -> "updateOne"
                                     [] DMLMode = "replace" -> "replaceOne"
                           ELSE "insertThree"
    /\ UNCHANGED <<phase, rows, normalOwner, tempKind, tempHandle,
                   oldSchema, oldTxn>>

\* A statement does not publish a row. An explicit transaction may commit
\* after a duplicate-key error, but that statement has no pending write.
CommitOld ==
    /\ oldTxn = "open" /\ stmtResult # "none"
    /\ rows' = CASE pendingOp = "updateOne" -> [rows EXCEPT ![1] = 3]
                [] pendingOp = "replaceOne" -> [rows EXCEPT ![1] = None, ![3] = 1]
                [] pendingOp = "insertThree" -> [rows EXCEPT ![3] = 1]
                [] OTHER -> rows
    /\ normalOwner' = CASE pendingOp = "updateOne" -> [normalOwner EXCEPT ![1] = None, ![3] = 1]
                       [] pendingOp \in {"replaceOne", "insertThree"} -> [normalOwner EXCEPT ![1] = 3]
                       [] OTHER -> normalOwner
    /\ oldTxn' = "committed"
    /\ pendingOp' = "none"
    /\ UNCHANGED <<phase, tempKind, tempHandle, oldSchema, stmtResult>>

RollbackOld ==
    /\ oldTxn = "open" /\ stmtResult # "none"
    /\ oldTxn' = "rolledBack"
    /\ pendingOp' = "none"
    /\ UNCHANGED <<phase, rows, normalOwner, tempKind, tempHandle,
                   oldSchema, stmtResult>>

FinishDDL ==
    /\ phase = "reinserted" /\ oldTxn \in {"committed", "rolledBack"}
    /\ phase' = "public"
    /\ UNCHANGED <<rows, normalOwner, tempKind, tempHandle,
                   oldSchema, oldTxn, stmtResult, pendingOp>>

Next == \/ \E s \in {"deleteOnly", "writeOnly"} : SelectEarly(s)
        \/ EarlyDelete \/ Backfill \/ EnterMerging \/ BeginOld
        \/ StopDoubleWrite \/ NewReinsert \/ OldDML
        \/ CommitOld \/ RollbackOld \/ FinishDDL
Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ phase \in {"chooseEarly", "deleteOnly", "writeOnly", "running",
                  "readyToMerge", "merging", "inapplicable", "reinserted", "public"}
    /\ rows \in [Handles -> Values \cup {None}]
    /\ normalOwner \in [Values -> Handles \cup {None}]
    /\ tempKind \in {"absent", "dDelete"}
    /\ tempHandle \in Handles \cup {None}
    /\ oldSchema \in {"none", "merging"}
    /\ oldTxn \in {"idle", "open", "committed", "rolledBack"}
    /\ stmtResult \in {"none", "success", "duplicate"}
    /\ pendingOp \in {"none", "insertThree", "updateOne", "replaceOne"}

UniqueCommittedRows ==
    \A h, k \in Handles : h # k => rows[h] = None \/ rows[k] = None \/ rows[h] # rows[k]

\* A statement result does not make its writes durable before CommitOld.
StatementNotDurable ==
    (oldTxn = "open" /\ stmtResult # "none") => rows = ReinsertedRows
RollbackRestoresRows == oldTxn = "rolledBack" => rows = ReinsertedRows
FailedStatementCommitPreservesState ==
    (oldTxn = "committed" /\ stmtResult = "duplicate") =>
      rows = ReinsertedRows /\ normalOwner = BaseRows
\* This witness must be violated when an explicit transaction commits after
\* its duplicate-key statement was rolled back.
NoFailedStatementCommit == oldTxn # "committed" \/ stmtResult # "duplicate"

ExpectedCommittedRows ==
    oldTxn = "committed" =>
      CASE DMLMode = "plain" -> rows = BaseRows
        [] DMLMode = "ignore" -> rows = BaseRows
        [] DMLMode = "ondup" -> rows = [BaseRows EXCEPT ![1] = 3]
        [] DMLMode = "replace" -> rows = [BaseRows EXCEPT ![1] = None, ![3] = 1]

IndexMatchesRows ==
    phase \in {"reinserted", "public"} =>
      \A v \in Values :
        /\ (normalOwner[v] = None) <=> ~(\E h \in Handles : rows[h] = v)
        /\ (normalOwner[v] # None => rows[normalOwner[v]] = v)
=============================================================================
