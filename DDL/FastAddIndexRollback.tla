---------------------- MODULE FastAddIndexRollback ----------------------
EXTENDS Integers, TLC

\* A single add-index job that fails while WriteReorganization/Running.
\* The job, index state, and schema version are modeled separately. The
\* preexisting b marker is on one key; rollback DML writes a different key.
\* No row contents, GC, owner failover, or lease duration is modeled.
CONSTANTS Nodes, PreserveRunningPhase, PreserveFirstConversion
ASSUME /\ Nodes = {0, 1}
       /\ PreserveRunningPhase \in BOOLEAN
       /\ PreserveFirstConversion \in BOOLEAN

VARIABLES step, job, indexState, backfillState, conversionCalls,
          rollbackVer, stepOutcomeVer, loaded, removalVer,
          indexPresent, preexistingMarker, rollbackWriteMarker
vars == <<step, job, indexState, backfillState, conversionCalls,
          rollbackVer, stepOutcomeVer, loaded, removalVer,
          indexPresent, preexistingMarker, rollbackWriteMarker>>
AllLoaded(v) == \A n \in Nodes : loaded[n] >= v

Init ==
    /\ step = "Running"
    /\ job = "Running"
    /\ indexState = "WriteReorganization"
    /\ backfillState = "Running"
    /\ conversionCalls = 0
    /\ rollbackVer = 0
    /\ stepOutcomeVer = 0
    /\ loaded = [n \in Nodes |-> 0]
    /\ removalVer = 0
    /\ indexPresent = TRUE
    /\ preexistingMarker = "b"
    /\ rollbackWriteMarker = "none"

\* convertAddIdxJob2RollbackJob publishes rollback metadata and records the
\* version in keepRollbackTransition, even though the trigger error returns.
FirstConversion ==
    /\ step = "Running"
    /\ job = "Running"
    /\ step' = "InStep"
    /\ job' = "Rollingback"
    /\ indexState' = IF PreserveRunningPhase
                      THEN "DeleteReorganization" ELSE "DeleteOnly"
    /\ conversionCalls' = 1
    /\ rollbackVer' = 1
    /\ stepOutcomeVer' = 1
    /\ UNCHANGED <<backfillState, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

\* The ingest error path can call the converter again in the same step.
\* Historically, a second call saw DeleteReorganization as the original
\* state, fell through to DeleteOnly, and published another version.
SecondConversion ==
    /\ step = "InStep"
    /\ conversionCalls = 1
    /\ step' = "InStep"
    /\ conversionCalls' = 2
    /\ IF PreserveFirstConversion
          THEN UNCHANGED <<indexState, rollbackVer, stepOutcomeVer>>
          ELSE /\ indexState' = "DeleteOnly"
               /\ rollbackVer' = rollbackVer + 1
               /\ stepOutcomeVer' = rollbackVer + 1
    /\ UNCHANGED <<job, backfillState, loaded, removalVer,
                   indexPresent, preexistingMarker, rollbackWriteMarker>>

CommitRollback ==
    /\ step = "InStep"
    /\ step' = "Published"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer,
                   indexPresent, preexistingMarker, rollbackWriteMarker>>

SyncRollbackNode(n) ==
    /\ step = "Published"
    /\ n \in Nodes
    /\ loaded[n] < rollbackVer
    /\ loaded' = [loaded EXCEPT ![n] = rollbackVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

FinishRollbackSync ==
    /\ step = "Published"
    /\ AllLoaded(rollbackVer)
    /\ step' = "Synced"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

\* GenTempIdxKeyByState chooses b in DeleteReorganization/Running and d in
\* DeleteOnly/Running. A node can use its loaded rollback schema while the
\* other node is still behind. This does not erase the preexisting b marker.
RollbackDMLDelete(n) ==
    /\ n \in Nodes
    /\ step \in {"Published", "Synced"}
    /\ loaded[n] >= rollbackVer
    /\ indexPresent
    /\ rollbackWriteMarker = "none"
    /\ rollbackWriteMarker' = IF indexState = "DeleteReorganization"
                              THEN "b" ELSE "d"
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer,
                   indexPresent, preexistingMarker>>

\* onDropIndex removes the index from DeleteReorganization directly. The
\* older DeleteOnly path needs one additional schema transition first.
AdvanceDeleteOnly ==
    /\ step = "Synced"
    /\ indexState = "DeleteOnly"
    /\ indexState' = "DeleteReorganization"
    /\ removalVer' = rollbackVer + 1
    /\ step' = "DropTransitionPublished"
    /\ UNCHANGED <<job, backfillState, conversionCalls, rollbackVer,
                   stepOutcomeVer, loaded, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

SyncDropNode(n) ==
    /\ step = "DropTransitionPublished"
    /\ n \in Nodes
    /\ loaded[n] < removalVer
    /\ loaded' = [loaded EXCEPT ![n] = removalVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

FinishDropSync ==
    /\ step = "DropTransitionPublished"
    /\ AllLoaded(removalVer)
    /\ step' = "Synced"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

RemoveIndex ==
    /\ step = "Synced"
    /\ indexState = "DeleteReorganization"
    /\ AllLoaded(rollbackVer)
    /\ step' = "RemovalPublished"
    /\ job' = "RollbackDone"
    /\ indexState' = "None"
    /\ indexPresent' = FALSE
    /\ removalVer' = IF removalVer = 0 THEN rollbackVer + 1
                      ELSE removalVer + 1
    /\ UNCHANGED <<backfillState, conversionCalls, rollbackVer,
                   stepOutcomeVer, loaded, preexistingMarker,
                   rollbackWriteMarker>>

SyncRemovalNode(n) ==
    /\ step = "RemovalPublished"
    /\ n \in Nodes
    /\ loaded[n] < removalVer
    /\ loaded' = [loaded EXCEPT ![n] = removalVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

FinishRemovalSync ==
    /\ step = "RemovalPublished"
    /\ AllLoaded(removalVer)
    /\ step' = "Done"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker>>

Next == FirstConversion \/ SecondConversion \/ CommitRollback \/
        (\E n \in Nodes : SyncRollbackNode(n)) \/ FinishRollbackSync \/
        (\E n \in Nodes : RollbackDMLDelete(n)) \/ AdvanceDeleteOnly \/
        (\E n \in Nodes : SyncDropNode(n)) \/ FinishDropSync \/
        RemoveIndex \/ (\E n \in Nodes : SyncRemovalNode(n)) \/
        FinishRemovalSync
Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ step \in {"Running", "InStep", "Published", "Synced",
                "DropTransitionPublished", "RemovalPublished", "Done"}
    /\ job \in {"Running", "Rollingback", "RollbackDone"}
    /\ indexState \in {"WriteReorganization", "DeleteOnly",
                      "DeleteReorganization", "None"}
    /\ backfillState = "Running"
    /\ conversionCalls \in 0..2
    /\ rollbackVer \in 0..2
    /\ stepOutcomeVer \in 0..2
    /\ loaded \in [Nodes -> 0..4]
    /\ removalVer \in 0..4
    /\ indexPresent \in BOOLEAN
    /\ preexistingMarker = "b"
    /\ rollbackWriteMarker \in {"none", "b", "d"}

\* Fixed-contract invariants. Historical configs select one at a time to
\* obtain a short witness for the corresponding pre-fix transition.
RunningRollbackPhase ==
    job = "Rollingback" => indexState = "DeleteReorganization"
FirstTransitionStable ==
    (conversionCalls = 2 /\ job = "Rollingback") =>
       /\ rollbackVer = 1
       /\ stepOutcomeVer = 1
       /\ indexState = "DeleteReorganization"
RollbackDMLWritesBackfillMarker ==
    rollbackWriteMarker # "none" => rollbackWriteMarker = "b"
ExistingMarkerRetained == preexistingMarker = "b"
SyncBeforeRemoval == ~indexPresent => AllLoaded(rollbackVer)
RemovalEventuallySynced == step = "Done" => AllLoaded(removalVer)

==========================================================================
