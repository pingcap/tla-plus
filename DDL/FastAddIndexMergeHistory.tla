------------------- MODULE FastAddIndexMergeHistory -------------------
EXTENDS Integers, Sequences, TLC

\* One physical temporary unique-index key can contain records for several
\* handles. The merge worker filters overwritten records, selects b-version
\* records, checks them against the normal key, and commits the batch atomically.
\* The first four cases match TestMergeTempIndexWorkerRetiresSkippedHistory.
\* Five more cases distinguish marker filtering from skipped replay.
CONSTANT PreFixSkippedTempCleanup
ASSUME PreFixSkippedTempCleanup \in BOOLEAN

Cases == {"skippedDelete", "skippedInsert", "skippedMulti", "replayedMulti",
          "dOnly", "mOnly", "bOverwrittenByM", "dThenB", "bThenM"}
NonReplayableCases == {"dOnly", "mOnly", "bOverwrittenByM"}
Record(kind, handle, keyVer) ==
    [kind |-> kind, handle |-> handle, keyVer |-> keyVer]
NoRecord == Record("none", 0, "none")

\* Raw records are chronological. Each history belongs to one physical key.
History(c) ==
    CASE c = "skippedDelete" -> <<Record("delete", 1, "b")>>
      [] c = "skippedInsert" -> <<Record("insert", 2, "b")>>
      [] c = "dOnly" -> <<Record("delete", 1, "d")>>
      [] c = "mOnly" -> <<Record("delete", 1, "m")>>
      [] c = "bOverwrittenByM" ->
            <<Record("delete", 1, "b"), Record("delete", 1, "m")>>
      [] c = "dThenB" ->
            <<Record("delete", 1, "d"), Record("insert", 2, "b")>>
      [] c = "bThenM" ->
            <<Record("delete", 1, "b"), Record("insert", 2, "m")>>
      [] OTHER -> <<Record("insert", 1, "b"), Record("delete", 1, "b"),
                   Record("insert", 2, "b")>>

\* Match TempIndexValue.FilterOverwritten: keep only the last record for each
\* handle, preserving the order of survivors. This precedes version filtering.
FilterOverwritten(history) ==
    LET positions == [i \in 1..Len(history) |-> i]
        kept == SelectSeq(positions,
            LAMBDA i: \A j \in (i + 1)..Len(history):
                history[j].handle # history[i].handle)
    IN [i \in 1..Len(kept) |-> history[kept[i]]]
ReplayableHistory(c) ==
    SelectSeq(FilterOverwritten(History(c)), LAMBDA record: record.keyVer = "b")
HasReplayable(c) == Len(ReplayableHistory(c)) > 0

\* At most two records survive: one for each handle. Padding is only for the
\* bounded replay calculation; NoRecord is not part of the physical history.
ReplayRecord(c, n) ==
    IF n <= Len(ReplayableHistory(c)) THEN ReplayableHistory(c)[n] ELSE NoRecord
ExpectedReplayableCount(c) ==
    IF c \in NonReplayableCases THEN 0
    ELSE IF c \in {"skippedMulti", "replayedMulti"} THEN 2 ELSE 1
InitialOwner(c) == IF c = "replayedMulti" THEN 1 ELSE 2

\* Row 2 is live. A delete for handle 1 must not erase its normal entry.
Skip(owner, record) ==
    record.kind = "none" \/
    (record.kind = "insert" /\ owner = record.handle) \/
    (record.kind = "delete" /\ owner = 2 /\ record.handle # 2)
Apply(owner, record) ==
    IF Skip(owner, record) THEN owner
    ELSE IF record.kind = "insert" THEN record.handle ELSE 0
AfterFirst(c) == Apply(InitialOwner(c), ReplayRecord(c, 1))
AfterBoth(c) == Apply(AfterFirst(c), ReplayRecord(c, 2))
AllSkipped(c) ==
    Skip(InitialOwner(c), ReplayRecord(c, 1)) /\
    Skip(AfterFirst(c), ReplayRecord(c, 2))
ReplayCount(c) ==
    (IF Skip(InitialOwner(c), ReplayRecord(c, 1)) THEN 0 ELSE 1) +
    (IF Skip(AfterFirst(c), ReplayRecord(c, 2)) THEN 0 ELSE 1)
ExpectedCount(c) == IF c = "replayedMulti" THEN 2 ELSE 0

VARIABLES phase, historyCase, normalOwner, tempPresent, replayedCount
vars == <<phase, historyCase, normalOwner, tempPresent, replayedCount>>

Init ==
    /\ phase = "pending"
    /\ historyCase \in Cases
    /\ normalOwner = InitialOwner(historyCase)
    /\ tempPresent = TRUE
    /\ replayedCount = 0

\* A d/m-only filtered history produces no worker records and keeps its key.
\* Otherwise the PR deletes the key even if every b record is skipped; before
\* the fix, deletion was inside the non-skipped branch of the worker loop.
\* One physical key's complete history is processed together even at batch 1.
Merge ==
    /\ phase = "pending"
    /\ phase' = "done"
    /\ normalOwner' = AfterBoth(historyCase)
    /\ tempPresent' = (~HasReplayable(historyCase) \/
                       (PreFixSkippedTempCleanup /\ AllSkipped(historyCase)))
    /\ replayedCount' = ReplayCount(historyCase)
    /\ UNCHANGED historyCase

Spec == Init /\ [][Merge]_vars
TypeOK ==
    /\ phase \in {"pending", "done"}
    /\ historyCase \in Cases
    /\ normalOwner \in 0..2
    /\ tempPresent \in BOOLEAN
    /\ replayedCount \in 0..2
NormalOwnerCorrect == phase # "done" \/ normalOwner = 2
ReplayCountCorrect == phase # "done" \/ replayedCount = ExpectedCount(historyCase)
ReplayableHistoryCorrect ==
    Len(ReplayableHistory(historyCase)) = ExpectedReplayableCount(historyCase)
SkippedHistoryRetired ==
    (phase = "done" /\ HasReplayable(historyCase)) => ~tempPresent
NonReplayableHistoryRetained ==
    (phase = "done" /\ historyCase \in NonReplayableCases) => tempPresent
=============================================================================
