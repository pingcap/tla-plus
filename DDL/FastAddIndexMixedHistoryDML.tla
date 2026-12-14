------------------ MODULE FastAddIndexMixedHistoryDML ------------------
EXTENDS FastAddIndexSQLLookup, FiniteSets, TLC

\* One local non-NULL unique key, value 10, and three row handles. Each
\* schedule starts with an empty physical temporary key. Zero means absent.
\* These bounded schedules follow source marker selection: WriteOnly d,
\* Running b, and Merging m. Snapshot import supplies the normal key.
\* An Inapplicable writer changes only row and normal-index keys. The old
\* Merging reader pins schema 5 before publication, but obtains a new coherent
\* read timestamp for each later observation. No concurrent writer intervenes
\* between a refresh and its lookup. This is not a general MVCC/lock model.
CONSTANT HistoryCase
ASSUME HistoryCase \in {"A", "B"}

Handles == {1, 2, 3}
EmptyRows == [h \in Handles |-> 0]
InitialRows == IF HistoryCase = "A" THEN EmptyRows
               ELSE [EmptyRows EXCEPT ![1] = 10]
View(rows, normal, temp) == [rows |-> rows, normal |-> normal, temp |-> temp]
InitialView == View(InitialRows, 0, <<>>)
Owners(rows) == {h \in Handles : rows[h] = 10}
RowOwner(rows) == IF Owners(rows) = {} THEN 0
                  ELSE CHOOSE h \in Owners(rows) : TRUE
EmptyRead == [ready |-> FALSE, ts |-> 0, view |-> InitialView]

OpsA == <<"dAdd1", "running", "snapshot", "import", "bDelete1",
          "merging", "mAdd2", "pin", "merge", "publish", "delete2",
          "refreshDelete", "probeDelete", "reuse3", "refreshReuse",
          "probeReuse">>
OpsB == <<"dDelete1", "running", "snapshot", "import", "bAdd2",
          "merging", "mDelete2", "mAdd2", "pin", "merge", "publish",
          "delete2", "refreshDelete", "probeDelete", "reuse3",
          "refreshReuse", "probeReuse">>
Ops == IF HistoryCase = "A" THEN OpsA ELSE OpsB

ExpectedRaw ==
    IF HistoryCase = "A"
    THEN <<Record("insert", 1, "d"), Record("delete", 1, "b"),
           Record("insert", 2, "m")>>
    ELSE <<Record("delete", 1, "d"), Record("insert", 2, "b"),
           Record("delete", 2, "m"), Record("insert", 2, "m")>>
ExpectedFiltered ==
    IF HistoryCase = "A"
    THEN <<Record("delete", 1, "b"), Record("insert", 2, "m")>>
    ELSE <<Record("delete", 1, "d"), Record("insert", 2, "m")>>
ExpectedReplay == IF HistoryCase = "A"
                  THEN <<Record("delete", 1, "b")>> ELSE <<>>

VARIABLE s
vars == <<s>>
Init == s = [pc |-> 1, stage |-> "WriteOnly", db |-> InitialView,
             versions |-> <<InitialView>>, snapshot |-> InitialView,
             captured |-> FALSE, imported |-> FALSE,
             pinned |-> FALSE, schemaVer |-> 0,
             merge |-> [done |-> FALSE, raw |-> <<>>, filtered |-> <<>>,
                       replay |-> <<>>, skipped |-> FALSE,
                       retired |-> FALSE],
             deleteRead |-> EmptyRead, deleteDone |-> FALSE,
             deleteResult |-> 0, reuseRead |-> EmptyRead,
             reuseDone |-> FALSE, reuseResult |-> 0]
Op == IF s.pc <= Len(Ops) THEN Ops[s.pc] ELSE "done"

\* Each accepted source DML step appends exactly one physical-key record.
\* INSERT checks the lookup under the schema and read view of its DDL phase.
Add(h, marker, schema) ==
    /\ Op = IF marker = "d" THEN "dAdd1"
             ELSE IF marker = "b" THEN "bAdd2" ELSE "mAdd2"
    /\ s.stage = IF marker = "d" THEN "WriteOnly"
                 ELSE IF marker = "b" THEN "Running" ELSE "Merging"
    /\ s.db.rows[h] = 0
    /\ DuplicateHandle(schema, 10, s.db.normal, s.db.temp,
                       s.db.rows, 0, 0) = 0
    /\ LET next == [s.db EXCEPT !.rows[h] = 10,
                 !.normal = IF marker = "m" THEN h ELSE @,
                 !.temp = Append(@, Record("insert", h, marker))]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                         !.versions = Append(@, next)]

Delete(h, marker) ==
    /\ Op = IF marker = "d" THEN "dDelete1"
             ELSE IF marker = "b" THEN "bDelete1" ELSE "mDelete2"
    /\ s.stage = IF marker = "d" THEN "WriteOnly"
                 ELSE IF marker = "b" THEN "Running" ELSE "Merging"
    /\ s.db.rows[h] = 10
    /\ LET next == [s.db EXCEPT !.rows[h] = 0,
                 !.normal = IF marker = "m" /\ @ = h THEN 0 ELSE @,
                 !.temp = Append(@, Record("delete", h, marker))]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                         !.versions = Append(@, next)]

StartRunning ==
    /\ Op = "running" /\ s.stage = "WriteOnly"
    /\ s' = [s EXCEPT !.pc = @ + 1, !.stage = "Running"]
TakeSnapshot ==
    /\ Op = "snapshot" /\ s.stage = "Running" /\ ~s.captured
    /\ Cardinality(Owners(s.db.rows)) <= 1
    /\ s' = [s EXCEPT !.pc = @ + 1, !.snapshot = s.db,
                      !.captured = TRUE]
ImportSnapshot ==
    /\ Op = "import" /\ s.captured /\ ~s.imported
    /\ LET next == [s.db EXCEPT !.normal = RowOwner(s.snapshot.rows)]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                         !.versions = Append(@, next), !.imported = TRUE]
StartMerging ==
    /\ Op = "merging" /\ s.stage = "Running" /\ s.imported
    /\ s' = [s EXCEPT !.pc = @ + 1, !.stage = "Merging"]
PinOldReader ==
    /\ Op = "pin" /\ s.stage = "Merging" /\ ~s.pinned
    /\ s' = [s EXCEPT !.pc = @ + 1, !.pinned = TRUE, !.schemaVer = 5]

\* Filter overwritten handles before selecting b records. The only surviving
\* b record is A's delete1. Its normal owner is live h2, so replay skips it;
\* committing that skipped batch still deletes the WHOLE physical temp key.
\* B's bAdd2 is overwritten by the later mAdd2, so no replay is attempted.
MergeKey ==
    /\ Op = "merge" /\ s.stage = "Merging" /\ s.pinned
    /\ ~s.merge.done
    /\ LET filtered == FilterHistory(s.db.temp)
           replay == SelectSeq(filtered, LAMBDA r: r.marker = "b")
           skipped == Len(replay) = 1 /\ replay[1].kind = "delete" /\
                      replay[1].handle # s.db.normal /\
                      s.db.rows[s.db.normal] # 0
           next == [s.db EXCEPT
                      !.normal = IF Len(replay) = 0 \/ skipped THEN @ ELSE 0,
                      !.temp = IF Len(replay) > 0 THEN <<>> ELSE @]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                !.versions = Append(@, next),
                !.merge = [done |-> TRUE, raw |-> s.db.temp,
                           filtered |-> filtered, replay |-> replay,
                           skipped |-> skipped, retired |-> Len(replay) > 0]]
Publish ==
    /\ Op = "publish" /\ s.stage = "Merging" /\ s.merge.done
    /\ s' = [s EXCEPT !.pc = @ + 1, !.stage = "Inapplicable"]

\* Inapplicable uses normal-index keys only; no temporary record is written.
DeleteTwo ==
    /\ Op = "delete2" /\ s.stage = "Inapplicable"
    /\ s.db.rows[2] = 10 /\ s.db.normal = 2
    /\ LET next == [s.db EXCEPT !.rows[2] = 0, !.normal = 0]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                         !.versions = Append(@, next)]
RefreshDelete ==
    /\ Op = "refreshDelete" /\ s.pinned
    /\ s' = [s EXCEPT !.pc = @ + 1,
               !.deleteRead = [ready |-> TRUE, ts |-> Len(s.versions),
                              view |-> s.db]]
ProbeDelete ==
    /\ Op = "probeDelete" /\ s.deleteRead.ready
    /\ LET v == s.deleteRead.view
       IN s' = [s EXCEPT !.pc = @ + 1, !.deleteDone = TRUE,
                !.deleteResult = DuplicateHandle(s.schemaVer, 10, v.normal,
                                                v.temp, v.rows, 0, 0)]
ReuseThree ==
    /\ Op = "reuse3" /\ s.stage = "Inapplicable"
    /\ Owners(s.db.rows) = {} /\ s.db.normal = 0 /\ s.db.rows[3] = 0
    /\ LET next == [s.db EXCEPT !.rows[3] = 10, !.normal = 3]
       IN s' = [s EXCEPT !.pc = @ + 1, !.db = next,
                         !.versions = Append(@, next)]
RefreshReuse ==
    /\ Op = "refreshReuse" /\ s.deleteDone
    /\ s' = [s EXCEPT !.pc = @ + 1,
               !.reuseRead = [ready |-> TRUE, ts |-> Len(s.versions),
                             view |-> s.db]]
ProbeReuse ==
    /\ Op = "probeReuse" /\ s.reuseRead.ready
    /\ LET v == s.reuseRead.view
       IN s' = [s EXCEPT !.pc = @ + 1, !.reuseDone = TRUE,
                !.reuseResult = DuplicateHandle(s.schemaVer, 10, v.normal,
                                               v.temp, v.rows, 0, 0)]

Next == Add(1, "d", 1) \/ Add(2, "b", 3) \/ Add(2, "m", 5)
     \/ Delete(1, "d") \/ Delete(1, "b") \/ Delete(2, "m")
     \/ StartRunning \/ TakeSnapshot \/ ImportSnapshot \/ StartMerging
     \/ PinOldReader \/ MergeKey \/ Publish \/ DeleteTwo
     \/ RefreshDelete \/ ProbeDelete \/ ReuseThree \/ RefreshReuse \/ ProbeReuse
Spec == Init /\ [][Next]_vars

EntryType == [kind: {"insert", "delete"}, handle: Handles,
              marker: {"d", "b", "m"}]
ViewOK(v) == /\ v.rows \in [Handles -> {0, 10}]
             /\ v.normal \in Handles \cup {0}
             /\ v.temp \in Seq(EntryType)
TypeOK ==
    /\ s.pc \in 1..(Len(Ops) + 1)
    /\ s.stage \in {"WriteOnly", "Running", "Merging", "Inapplicable"}
    /\ ViewOK(s.db) /\ ViewOK(s.snapshot)
    /\ Len(s.versions) <= 10
    /\ \A i \in 1..Len(s.versions): ViewOK(s.versions[i])
    /\ s.schemaVer \in {0, 5}
    /\ s.merge.raw \in Seq(EntryType)
    /\ s.merge.filtered \in Seq(EntryType)
    /\ s.merge.replay \in Seq(EntryType)
    /\ ViewOK(s.deleteRead.view) /\ ViewOK(s.reuseRead.view)
    /\ s.deleteResult \in Handles \cup {0}
    /\ s.reuseResult \in Handles \cup {0}
SnapshotSourceValid ==
    /\ (s.captured =>
          s.snapshot.rows = IF HistoryCase = "A"
                            THEN [EmptyRows EXCEPT ![1] = 10]
                            ELSE EmptyRows)
    /\ (s.imported => s.captured)
SourceHistoryBuilt == s.merge.done => s.merge.raw = ExpectedRaw
FilteredReplayCorrect ==
    s.merge.done => /\ s.merge.filtered = ExpectedFiltered
                    /\ s.merge.replay = ExpectedReplay
                    /\ s.merge.skipped = (HistoryCase = "A")
AtomicKeyCleanup ==
    s.merge.done => /\ s.merge.retired = (HistoryCase = "A")
                    /\ s.db.temp = IF HistoryCase = "A" THEN <<>> ELSE ExpectedRaw
NormalMatchesRows ==
    s.merge.done => /\ Cardinality(Owners(s.db.rows)) <= 1
                    /\ s.db.normal = RowOwner(s.db.rows)
SchemaPinned == s.pinned => s.schemaVer = 5
ReadViewsCoherent ==
    /\ (s.deleteRead.ready =>
          /\ s.deleteRead.ts \in 1..Len(s.versions)
          /\ s.deleteRead.view = s.versions[s.deleteRead.ts])
    /\ (s.reuseRead.ready =>
          /\ s.reuseRead.ts \in 1..Len(s.versions)
          /\ s.reuseRead.view = s.versions[s.reuseRead.ts])
    /\ (s.deleteDone => s.deleteRead.ready)
    /\ (s.reuseDone => s.reuseRead.ready)

\* The oracles use only rows in the corresponding coherent read, never the
\* lookup result or normal/temp index to compute the expected owner.
PostDeleteNoOwner ==
    s.deleteDone => /\ RowOwner(s.deleteRead.view.rows) = 0
                    /\ s.deleteResult = 0
PostReuseCorrectOwner ==
    s.reuseDone => /\ RowOwner(s.reuseRead.view.rows) = 3
                   /\ s.reuseResult = 3
NoDeleteProbeReached == ~s.deleteDone
NoReuseProbeReached == ~s.reuseDone
=============================================================================
