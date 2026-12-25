---------------------- MODULE FastAddIndexRollback ----------------------
EXTENDS Integers, TLC

\* A single add-index job that fails while WriteReorganization/Running.
\* The job, index state, and schema version are modeled separately. The
\* preexisting b marker is on one key; rollback DML writes a different key.
\* Current rollback first publishes DeleteOnly, then DeleteReorganization.
\* PreserveRunningPhase selects the earlier direct DeleteReorganization path.
\* No row contents, GC, owner failover, or lease duration is modeled.
CONSTANTS Nodes, PreserveRunningPhase, PreserveFirstConversion
ASSUME /\ Nodes = {0, 1}
       /\ PreserveRunningPhase \in BOOLEAN
       /\ PreserveFirstConversion \in BOOLEAN

VARIABLES step, job, indexState, backfillState, conversionCalls,
          rollbackVer, stepOutcomeVer, loaded, removalVer,
          indexPresent, preexistingMarker, rollbackWriteMarker, rollbackWriteState
vars == <<step, job, indexState, backfillState, conversionCalls,
          rollbackVer, stepOutcomeVer, loaded, removalVer,
          indexPresent, preexistingMarker, rollbackWriteMarker, rollbackWriteState>>
AllLoaded(v) == \A n \in Nodes : loaded[n] >= v
InitialRollbackState ==
    IF PreserveRunningPhase /\ (conversionCalls < 2 \/ PreserveFirstConversion)
    THEN "DeleteReorganization" ELSE "DeleteOnly"
LoadedRollbackState(n) ==
    IF loaded[n] = rollbackVer THEN InitialRollbackState
    ELSE "DeleteReorganization"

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
    /\ rollbackWriteState = "none"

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
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

\* Local ingest may request conversion again after runReorgJobAndHandleErr.
\* convertAddIdxJob2RollbackJob returns the recorded step version if already
\* rolling back. Without that guard, unchanged DeleteOnly metadata returns 0.
SecondConversion ==
    /\ step = "InStep"
    /\ conversionCalls = 1
    /\ step' = "InStep"
    /\ conversionCalls' = 2
    /\ IF PreserveFirstConversion /\ job = "Rollingback"
          THEN UNCHANGED <<indexState, rollbackVer, stepOutcomeVer>>
          ELSE /\ indexState' = "DeleteOnly"
               /\ rollbackVer' = IF PreserveRunningPhase THEN rollbackVer + 1
                                   ELSE rollbackVer
               /\ stepOutcomeVer' = IF PreserveRunningPhase THEN rollbackVer + 1
                                      ELSE 0
    /\ UNCHANGED <<job, backfillState, loaded, removalVer,
                   indexPresent, preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

CommitRollback ==
    /\ step = "InStep"
    /\ step' = "Published"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer,
                   indexPresent, preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

SyncRollbackNode(n) ==
    /\ step = "Published"
    /\ n \in Nodes
    /\ loaded[n] < rollbackVer
    /\ loaded' = [loaded EXCEPT ![n] = rollbackVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

FinishRollbackSync ==
    /\ step = "Published"
    \* The scheduler skips the wait when the step returns version zero.
    /\ AllLoaded(stepOutcomeVer)
    /\ step' = "Synced"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

\* GenTempIdxKeyByState chooses d in DeleteOnly/Running and b after the
\* DeleteReorganization transition. A node uses its own loaded schema while
\* another node is behind; neither write erases the preexisting key's b marker.
RollbackDMLDelete(n) ==
    /\ n \in Nodes
    /\ step \in {"Published", "Synced", "DropTransitionPublished"}
    /\ loaded[n] >= rollbackVer
    /\ indexPresent
    /\ rollbackWriteMarker = "none"
    /\ rollbackWriteState' = LoadedRollbackState(n)
    /\ rollbackWriteMarker' = IF LoadedRollbackState(n) = "DeleteOnly"
                              THEN "d" ELSE "b"
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer,
                   indexPresent, preexistingMarker>>

\* onDropIndex publishes DeleteReorganization from DeleteOnly, synchronizes
\* that version, and removes the index on the following DDL step.
AdvanceDeleteOnly ==
    /\ step = "Synced"
    /\ indexState = "DeleteOnly"
    /\ indexState' = "DeleteReorganization"
    /\ removalVer' = rollbackVer + 1
    /\ step' = "DropTransitionPublished"
    /\ UNCHANGED <<job, backfillState, conversionCalls, rollbackVer,
                   stepOutcomeVer, loaded, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

SyncDropNode(n) ==
    /\ step = "DropTransitionPublished"
    /\ n \in Nodes
    /\ loaded[n] < removalVer
    /\ loaded' = [loaded EXCEPT ![n] = removalVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

FinishDropSync ==
    /\ step = "DropTransitionPublished"
    /\ AllLoaded(removalVer)
    /\ step' = "Synced"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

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
                   rollbackWriteMarker, rollbackWriteState>>

SyncRemovalNode(n) ==
    /\ step = "RemovalPublished"
    /\ n \in Nodes
    /\ loaded[n] < removalVer
    /\ loaded' = [loaded EXCEPT ![n] = removalVer]
    /\ UNCHANGED <<step, job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

FinishRemovalSync ==
    /\ step = "RemovalPublished"
    /\ AllLoaded(removalVer)
    /\ step' = "Done"
    /\ UNCHANGED <<job, indexState, backfillState, conversionCalls,
                   rollbackVer, stepOutcomeVer, loaded, removalVer, indexPresent,
                   preexistingMarker, rollbackWriteMarker, rollbackWriteState>>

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
    /\ rollbackWriteState \in {"none", "DeleteOnly", "DeleteReorganization"}

\* Current-contract invariants. Historical configs disable one behavior to
\* obtain a short witness for the earlier phase or lost step-outcome version.
CurrentRollbackStartsDeleteOnly ==
    (job = "Rollingback" /\ removalVer = 0) => indexState = "DeleteOnly"
FirstTransitionStable ==
    job = "Rollingback" =>
       /\ rollbackVer = 1
       /\ stepOutcomeVer = rollbackVer
       /\ (removalVer = 0 => indexState = InitialRollbackState)
RollbackDMLMarkerMatchesSchema ==
    CASE rollbackWriteState = "DeleteOnly" -> rollbackWriteMarker = "d"
      [] rollbackWriteState = "DeleteReorganization" -> rollbackWriteMarker = "b"
      [] OTHER -> rollbackWriteMarker = "none"
ExistingMarkerRetained == preexistingMarker = "b"
SyncBeforeDrop ==
    (step = "Synced" /\ indexState = "DeleteOnly") => AllLoaded(rollbackVer)
SyncBeforeRemoval == ~indexPresent => AllLoaded(removalVer - 1)
CurrentRollbackHasTwoTransitions ==
    (~PreserveRunningPhase /\ ~indexPresent) => removalVer = 3
RemovalEventuallySynced == step = "Done" => AllLoaded(removalVer)

==========================================================================
