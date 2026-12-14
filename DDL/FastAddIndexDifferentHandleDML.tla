------------------ MODULE FastAddIndexDifferentHandleDML ------------------
EXTENDS FastAddIndexSQLLookup, FiniteSets

\* Bounded non-pipelined pessimistic RR. Key 10 is not merged in the witness.
\* No new writes occur after the old reader takes its abstract FOR UPDATE locks.
CONSTANTS ReadMode, ProbeTiming, Statement, InsertMode, PreserveHistory
ASSUME /\ ReadMode \in {"old", "fresh"}
       /\ ProbeTiming \in {"premerge", "postmerge"}
       /\ Statement \in {"lookup", "ondup"}
       /\ InsertMode \in {"plain", "ignore"}
       /\ PreserveHistory \in BOOLEAN
       /\ (InsertMode = "ignore" /\ ~PreserveHistory =>
              ReadMode = "fresh" /\ ProbeTiming = "premerge")
       /\ (ReadMode = "old" =>
              ProbeTiming = "premerge" /\ Statement = "lookup")
Handles == {1, 2, 3}
Values == {10, 20}
EmptyRows == [h \in Handles |-> 0]
EmptyC == [h \in Handles |-> 0]
EmptyNormal == [v \in Values |-> 0]
EmptyTemp == [v \in Values |-> <<>>]
View(r, c, n, t) == [rows |-> r, c |-> c, normal |-> n, temp |-> t]
InitialView == View([EmptyRows EXCEPT ![1] = 10], EmptyC,
                    EmptyNormal, EmptyTemp)
Owner(v, value) ==
    IF {h \in Handles : v.rows[h] = value} = {} THEN 0
    ELSE CHOOSE h \in Handles : v.rows[h] = value
Lookup(ver, v) == DuplicateHandle(ver, 10, v.normal[10], v.temp[10],
                                  v.rows, 0, 0)

VARIABLE s
vars == <<s>>
Init ==
    s = [phase |-> "backfill", ddl |-> "running", db |-> InitialView,
         versions |-> <<>>, schemaVer |-> 0, readTS |-> 0,
         readView |-> InitialView, work |-> InitialView,
         base |-> InitialView, duplicate |-> 0,
         observed |-> FALSE, result |-> "none", txn |-> "idle",
         locks |-> FALSE, merged |-> FALSE]

Backfill ==
    /\ s.phase = "backfill"
    /\ LET next == [s.db EXCEPT !.normal[10] = 1]
       IN s' = [s EXCEPT !.db = next, !.versions = <<next>>,
                        !.phase = "oldStart"]
\* The old observation pins Running schema 3 before the newer writes.
StartOld ==
    /\ s.phase = "oldStart" /\ ReadMode = "old"
    /\ s' = [s EXCEPT !.schemaVer = 3, !.readTS = 1,
                     !.readView = s.db, !.txn = "open", !.phase = "move"]
SkipOld ==
    /\ s.phase = "oldStart" /\ ReadMode = "fresh"
    /\ s' = [s EXCEPT !.phase = "move"]

\* Running [b] writes leave the normal key pending DDL merge.
\* Source: TiDB PR #74429 at commit 84ff159a69,
\* pkg/table/tables/index.go temp-index path.
MoveOne ==
    /\ s.phase = "move"
    /\ LET next == [s.db EXCEPT !.rows[1] = 20,
                     !.temp[10] = Append(@, Record("delete", 1, "b")),
                     !.temp[20] = Append(@, Record("insert", 1, "b"))]
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.phase = "insertTwo"]
\* Running same-handle [b] delete hides normal[10]=1 for row-2 insert.
\* IGNORE has already performed this check when it calls DupKeyCheckSkip.
\* PreserveHistory=FALSE injects the historical Encode(nil) loss of history.
InsertTwo ==
    /\ s.phase = "insertTwo" /\ Lookup(3, s.db) = 0
    /\ LET next == [s.db EXCEPT !.rows[2] = 10,
                     !.temp[10] = IF InsertMode = "ignore" /\ ~PreserveHistory
                                 THEN <<Record("insert", 2, "b")>>
                                 ELSE Append(@, Record("insert", 2, "b"))]
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.phase = "deleteTwo"]
DeleteTwo ==
    /\ s.phase = "deleteTwo"
    /\ LET next == [s.db EXCEPT !.rows[2] = 0,
                     !.temp[10] = Append(@, Record("delete", 2, "b"))]
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.phase = "merging"]

EnterMerging ==
    /\ s.phase = "merging"
    /\ s' = [s EXCEPT !.ddl = "merging",
                     !.phase = IF ReadMode = "old" THEN "read"
                               ELSE "openMerging"]
OpenMerging ==
    /\ s.phase = "openMerging" /\ ReadMode = "fresh"
    /\ s' = [s EXCEPT !.schemaVer = 5, !.readTS = Len(s.versions),
                     !.readView = s.db, !.txn = "open",
                     !.phase = IF ProbeTiming = "postmerge"
                               THEN "mergeKeys" ELSE "read"]
\* The atomic merge outcome is assumed here and cross-checked by
\* FastAddIndexMergeHistory and the history/DML companion. These guards
\* require the precise physical history that yields the cleanup outcome:
\* replay filtered [b] deletes for 10, insert normal[20], retire temp keys.
MergeKeys ==
    /\ s.phase = "mergeKeys"
    /\ s.db.rows[1] = 20 /\ s.db.rows[2] = 0 /\ s.db.rows[3] = 0
    /\ s.db.normal[10] = 1 /\ s.db.normal[20] = 0
    /\ FilterHistory(s.db.temp[10]) =
         <<Record("delete", 1, "b"), Record("delete", 2, "b")>>
    /\ s.db.temp[20] = <<Record("insert", 1, "b")>>
    /\ LET next == [s.db EXCEPT !.normal[10] = 0,
                     !.normal[20] = 1, !.temp[10] = <<>>,
                     !.temp[20] = <<>>]
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.merged = TRUE,
                        !.phase = "read"]
KeepOldRead ==
    /\ s.phase = "read" /\ ReadMode = "old"
    /\ s' = [s EXCEPT !.phase = "probe"]
RefreshRead ==
    /\ s.phase = "read" /\ ReadMode = "fresh"
    /\ s' = [s EXCEPT !.readTS = Len(s.versions),
                     !.readView = s.db, !.work = s.db, !.locks = TRUE,
                     !.phase = IF Statement = "lookup" THEN "probe"
                               ELSE "statement"]
Probe ==
    /\ s.phase = "probe" /\ Statement = "lookup"
    /\ s' = [s EXCEPT !.duplicate = Lookup(s.schemaVer, s.readView),
                     !.observed = TRUE, !.txn = "observed", !.phase = "done"]

\* insert.go:284-305 uses the lookup's returned handle to update row c.
OnDuplicate ==
    /\ s.phase = "statement" /\ Statement = "ondup" /\ s.locks
    /\ LET h == Lookup(s.schemaVer, s.work)
           next == IF h = 0
                   THEN [s.work EXCEPT !.rows[3] = 10, !.c[3] = 0,
                        !.normal[10] = 3,
                        !.temp[10] = Append(@, Record("insert", 3, "m"))]
                   ELSE [s.work EXCEPT !.c[h] = @ + 1]
       IN s' = [s EXCEPT !.base = s.work, !.work = next,
                        !.duplicate = h, !.observed = TRUE,
                        !.result = IF h = 0 THEN "insert"
                                   ELSE "update", !.phase = "commit"]
Commit ==
    /\ s.phase = "commit" /\ s.readTS = Len(s.versions) /\ s.locks
    /\ s' = [s EXCEPT !.db = s.work, !.txn = "committed",
                     !.phase = "done"]

Next == Backfill \/ StartOld \/ SkipOld \/ MoveOne \/ InsertTwo
        \/ DeleteTwo \/ EnterMerging \/ OpenMerging \/ MergeKeys
        \/ KeepOldRead \/ RefreshRead \/ Probe \/ OnDuplicate \/ Commit
Spec == Init /\ [][Next]_vars

ViewOK(v) ==
    /\ v.rows \in [Handles -> Values \cup {0}]
    /\ v.c \in [Handles -> 0..1]
    /\ v.normal \in [Values -> Handles \cup {0}]
    /\ \A value \in Values :
         /\ Len(v.temp[value]) <= 4
         /\ \A i \in 1..Len(v.temp[value]) :
              v.temp[value][i] \in [kind : {"insert", "delete"},
                                    handle : Handles, marker : {"b", "m"}]
TypeOK ==
    /\ s.phase \in {"backfill", "oldStart", "move", "insertTwo",
                    "deleteTwo", "merging", "openMerging", "mergeKeys",
                    "read", "probe", "statement", "commit", "done"}
    /\ s.ddl \in {"running", "merging"}
    /\ ViewOK(s.db) /\ ViewOK(s.readView) /\ ViewOK(s.work)
    /\ ViewOK(s.base)
    /\ Len(s.versions) <= 5
    /\ \A i \in 1..Len(s.versions) : ViewOK(s.versions[i])
    /\ s.schemaVer \in {0, 3, 5}
    /\ s.readTS \in 0..Len(s.versions)
    /\ s.duplicate \in Handles \cup {0}
    /\ s.result \in {"none", "insert", "update"}
    /\ s.txn \in {"idle", "open", "observed", "committed"}
    /\ s.observed \in BOOLEAN /\ s.locks \in BOOLEAN
    /\ s.merged \in BOOLEAN
ReadViewCoherent == s.readTS = 0 \/ s.readView = s.versions[s.readTS]
OldObservationReadOnly == ReadMode # "old" \/ s.txn # "committed"
CommitUsesRefreshedView ==
    s.txn # "committed" \/
      (s.readTS = Len(s.versions) /\ s.locks /\ s.readView = s.base)

\* Independent row oracle: returned handle must own indexed value 10.
WrongHandleNeverReturned ==
    ~s.observed \/ s.duplicate = 0 \/ s.readView.rows[s.duplicate] = 10
ExpectedRows ==
    IF Owner(s.base, 10) = 0
    THEN [s.base.rows EXCEPT ![3] = 10] ELSE s.base.rows
ExpectedC ==
    LET owner == Owner(s.base, 10)
    IN IF owner = 0 THEN s.base.c
       ELSE [s.base.c EXCEPT ![owner] = @ + 1]
ODKUOutcomeCorrect ==
    s.txn # "committed" \/
      /\ s.db.rows = ExpectedRows
      /\ s.db.c = ExpectedC
      /\ s.result = IF Owner(s.base, 10) = 0 THEN "insert" ELSE "update"

ScenarioCovered ==
    /\ s.phase = "done" /\ s.observed
    /\ CASE ReadMode = "old" ->
               s.txn = "observed" /\ s.schemaVer = 3 /\ s.readTS = 1
               /\ s.readView.rows[1] = 10 /\ s.duplicate = 1
         [] ProbeTiming = "premerge" /\ Statement = "lookup" ->
               s.txn = "observed" /\ s.schemaVer = 5 /\ s.readTS = 4
               /\ s.readView.rows[1] = 20 /\ s.readView.normal[10] = 1
               /\ s.readView.temp[10] = <<Record("delete", 1, "b"),
                    Record("insert", 2, "b"), Record("delete", 2, "b")>>
               /\ s.duplicate = 0 /\ Owner(s.readView, 10) = 0
         [] ProbeTiming = "premerge" /\ Statement = "ondup" ->
               s.txn = "committed" /\ s.schemaVer = 5 /\ s.readTS = 4
               /\ s.base.rows[1] = 20 /\ s.base.normal[10] = 1
               /\ s.base.temp[10] = <<Record("delete", 1, "b"),
                    Record("insert", 2, "b"), Record("delete", 2, "b")>>
               /\ s.duplicate = 0 /\ s.db.c[1] = 0 /\ s.db.rows[3] = 10
               /\ Owner(s.base, 10) = 0
         [] ProbeTiming = "postmerge" /\ Statement = "lookup" ->
               s.txn = "observed" /\ s.merged /\ s.readTS = 5
               /\ s.readView.normal[10] = 0
               /\ s.readView.temp[10] = <<>> /\ s.duplicate = 0
         [] OTHER ->
               s.txn = "committed" /\ s.merged /\ s.readTS = 5
               /\ s.base.normal[10] = 0 /\ s.base.temp[10] = <<>>
               /\ s.duplicate = 0 /\ s.db.rows[3] = 10
               /\ s.db.c[1] = 0
NoScenarioReached == ~ScenarioCovered
=============================================================================
