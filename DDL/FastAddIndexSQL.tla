-------------------------- MODULE FastAddIndexSQL --------------------------
EXTENDS FastAddIndexLookup

\* One DDL actor, two DML sessions, three handles, two non-NULL unique values.
\* Normal non-pipelined pessimistic RR with in-place constraint checks.
\* Old read views are observations only. Writes follow an explicit refresh
\* after the newer writer finishes; no further concurrent writes are allowed.
\* FixedLookup=TRUE uses the current temporary-key lookup;
\* FALSE preserves historical lookup and IGNORE behavior as a control.
CONSTANTS Marker, EntryKind, ReuseValue, FixedLookup, SQLMode, ReadMode,
          FinishMode, InjectBadRollback
ASSUME /\ Marker \in {"d", "m"}
       /\ EntryKind \in {"insert", "delete", "absent"}
       /\ ReuseValue \in BOOLEAN /\ FixedLookup \in BOOLEAN
       /\ SQLMode \in {"lookup", "plain", "ignore", "ondup", "replace"}
       /\ ReadMode \in {"old", "refresh"}
       /\ FinishMode \in {"commit", "rollback"}
       /\ InjectBadRollback \in BOOLEAN
       /\ (SQLMode # "lookup" => ReadMode = "refresh")

Handles == {1, 2, 3}
Values == {1, 2}
EmptyRows == [h \in Handles |-> 0]
EmptyNormal == [v \in Values |-> 0]
EmptyTemp == [v \in Values |-> <<>>]
View(r, p, n, t) == [rows |-> r, payload |-> p, normal |-> n, temp |-> t]
EmptyView == View(EmptyRows, EmptyRows, EmptyNormal, EmptyTemp)
Owners(view, value) == {h \in Handles : view.rows[h] = value}
Owner(view, value) ==
    IF Owners(view, value) = {} THEN 0
    ELSE CHOOSE h \in Owners(view, value) : TRUE
IndexFor(view) == [v \in Values |-> Owner(view, v)]
Lookup(view) == DuplicateOwner(view.normal[1], view.temp[1], view.rows,
                               "m", FixedLookup)

InsertCandidate(view) ==
    [view EXCEPT !.rows[3] = 1, !.payload[3] = 0, !.normal[1] = 3,
                 !.temp[1] = Append(@, Entry("insert", 3, "m"))]
\* Current DupKeyCheckSkip still skips constraints but retains temp history.
\* The historical control models the earlier Encode(nil) behavior.
InsertAfterIgnoreCheck(view) ==
    IF FixedLookup THEN InsertCandidate(view)
    ELSE [InsertCandidate(view) EXCEPT !.temp[1] = <<Entry("insert", 3, "m")>>]
UpdatePayload(view, h) == [view EXCEPT !.payload[h] = @ + 1]
DeleteReturnedRow(view, h) ==
    LET value == view.rows[h]
    IN [view EXCEPT !.rows[h] = 0, !.payload[h] = 0,
                   !.normal[value] = IF @ = h THEN 0 ELSE @,
                   !.temp[value] = Append(@, Entry("delete", h, "m"))]

VARIABLE s
vars == <<s>>

Init ==
    s = [phase |-> "seed", ddlStage |-> "writeOnly",
         db |-> IF EntryKind = "insert" THEN EmptyView
                ELSE [EmptyView EXCEPT !.rows[1] = 1],
         versions |-> <<>>, oldSchema |-> "none", readTS |-> 0,
         readView |-> EmptyView, work |-> EmptyView, base |-> EmptyView,
         result |-> "none", warnings |-> 0, firstHandle |-> 0,
         lastHandle |-> 0, removed |-> {}, txn |-> "idle",
         priorDone |-> FALSE, lookupDone |-> FALSE,
         ignoreChecked |-> FALSE, rollbackDone |-> FALSE,
         locksHeld |-> FALSE]

SeedBeforeBackfill ==
    /\ s.phase = "seed"
    /\ LET seeded ==
             IF Marker = "d" /\ EntryKind # "absent"
             THEN [s.db EXCEPT
                    !.rows[1] = IF EntryKind = "insert" THEN 1 ELSE 0,
                    !.temp[1] = <<Entry(EntryKind, 1, "d")>>]
             ELSE s.db
       IN s' = [s EXCEPT !.db = seeded, !.phase = "backfill"]

Backfill ==
    /\ s.phase = "backfill"
    /\ s' = [s EXCEPT !.db.normal = IndexFor(s.db),
                     !.ddlStage = "merging", !.phase = "mergeSeed"]

SeedDuringMerging ==
    /\ s.phase = "mergeSeed"
    /\ LET seeded ==
             IF Marker = "m" /\ EntryKind # "absent"
             THEN [s.db EXCEPT
                    !.rows[1] = IF EntryKind = "insert" THEN 1 ELSE 0,
                    !.normal[1] = IF EntryKind = "insert" THEN 1 ELSE 0,
                    !.temp[1] = <<Entry(EntryKind, 1, "m")>>]
             ELSE s.db
       IN s' = [s EXCEPT !.db = seeded, !.phase = "begin"]

BeginOld ==
    /\ s.phase = "begin"
    /\ s' = [s EXCEPT !.versions = <<s.db>>, !.readTS = 1,
                     !.readView = s.db, !.oldSchema = "merging",
                     !.txn = "open", !.phase = "publish"]

\* The pure d/m key is skipped by merge and remains physically present.
PublishInapplicable ==
    /\ s.phase = "publish"
    /\ s' = [s EXCEPT !.ddlStage = "inapplicable", !.phase = "move"]

NewMove ==
    /\ s.phase = "move"
    /\ LET next == [s.db EXCEPT !.rows[1] = 2, !.normal[1] = 0,
                                !.normal[2] = 1]
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.phase = "reuse"]

NewReuse ==
    /\ s.phase = "reuse"
    /\ LET next == IF ReuseValue
                   THEN [s.db EXCEPT !.rows[2] = 1, !.normal[1] = 2]
                   ELSE s.db
       IN s' = [s EXCEPT !.db = next,
                        !.versions = Append(@, next), !.phase = "read"]

KeepOldReadView ==
    /\ s.phase = "read" /\ ReadMode = "old"
    /\ s' = [s EXCEPT !.work = s.readView, !.phase = "probe"]

\* Models the drained SELECT ... FOR UPDATE used by the Go regression.
\* Row, normal-index, and temp-index reads all move to the same version.
RefreshReadView ==
    /\ s.phase = "read" /\ ReadMode = "refresh"
    /\ s' = [s EXCEPT !.readTS = Len(s.versions), !.readView = s.db,
                     !.work = s.db, !.locksHeld = TRUE,
                     !.phase = IF SQLMode = "lookup" THEN "probe" ELSE "prior"]

Probe ==
    /\ s.phase = "probe" /\ SQLMode = "lookup"
    /\ s' = [s EXCEPT !.firstHandle = Lookup(s.readView),
                     !.lookupDone = TRUE, !.txn = "observed", !.phase = "done"]

\* An earlier successful statement is in the transaction buffer, not durable.
PriorStatement ==
    /\ s.phase = "prior" /\ s.locksHeld /\ s.work.rows[1] = 2
    /\ LET next == UpdatePayload(s.work, 1)
       IN s' = [s EXCEPT !.work = next, !.base = next,
                        !.priorDone = TRUE, !.phase = "statement"]

NonReplaceStatement ==
    /\ s.phase = "statement" /\ SQLMode \in {"plain", "ignore", "ondup"}
    /\ LET duplicate == Lookup(s.work)
           ignored == SQLMode = "ignore" /\
               (IF FixedLookup THEN duplicate # 0
                ELSE Len(s.work.temp[1]) > 0 \/ s.work.normal[1] # 0)
           missing == SQLMode = "ondup" /\ duplicate # 0 /\
                      s.work.rows[duplicate] = 0
           result == IF ignored THEN "warning"
                     ELSE IF SQLMode = "plain" /\ duplicate # 0 THEN "duplicate"
                     ELSE IF missing THEN "missing" ELSE "success"
           next == IF ignored \/ result \in {"duplicate", "missing"}
                   THEN s.work
                   ELSE IF SQLMode = "ondup" /\ duplicate # 0
                        THEN UpdatePayload(s.work, duplicate)
                        ELSE IF SQLMode = "ignore" THEN InsertAfterIgnoreCheck(s.work)
                        ELSE InsertCandidate(s.work)
       IN s' = [s EXCEPT !.work = next, !.firstHandle = duplicate,
                        !.lastHandle = duplicate, !.result = result,
                        !.ignoreChecked = SQLMode = "ignore",
                        !.warnings = IF ignored THEN 1 ELSE 0,
                        !.phase = IF result \in {"duplicate", "missing"}
                                  THEN "statementRollback" ELSE "finish"]

\* REPLACE loops through the actual lookup result; deletion is only staged.
ReplaceStep ==
    /\ s.phase \in {"statement", "recheck"} /\ SQLMode = "replace"
    /\ LET duplicate == Lookup(s.work)
       IN IF duplicate = 0
          THEN s' = [s EXCEPT !.work = InsertCandidate(s.work),
                             !.result = "success", !.lastHandle = 0,
                             !.phase = "finish"]
          ELSE IF s.work.rows[duplicate] = 0
          THEN s' = [s EXCEPT !.lastHandle = duplicate, !.result = "missing",
                             !.phase = "statementRollback"]
          ELSE s' = [s EXCEPT !.work = DeleteReturnedRow(s.work, duplicate),
                             !.firstHandle = IF s.phase = "statement"
                                             THEN duplicate ELSE @,
                             !.lastHandle = duplicate,
                             !.removed = @ \cup {duplicate}, !.phase = "recheck"]

StatementRollback ==
    /\ s.phase = "statementRollback"
    /\ s' = [s EXCEPT !.work = IF InjectBadRollback THEN s.work ELSE s.base,
                     !.rollbackDone = TRUE, !.phase = "finish"]

FinishTransaction ==
    /\ s.phase = "finish" /\ s.readTS = Len(s.versions) /\ s.locksHeld
    /\ s' = [s EXCEPT !.db = IF FinishMode = "commit" THEN s.work ELSE s.db,
                     !.txn = IF FinishMode = "commit" THEN "committed"
                             ELSE "rolledBack",
                     !.ddlStage = "public", !.phase = "done"]

Next == SeedBeforeBackfill \/ Backfill \/ SeedDuringMerging \/ BeginOld
        \/ PublishInapplicable \/ NewMove \/ NewReuse \/ KeepOldReadView
        \/ RefreshReadView \/ Probe \/ PriorStatement \/ NonReplaceStatement
        \/ ReplaceStep \/ StatementRollback \/ FinishTransaction
Spec == Init /\ [][Next]_vars

ViewOK(view) ==
    /\ view.rows \in [Handles -> Values \cup {0}]
    /\ view.payload \in [Handles -> 0..2]
    /\ view.normal \in [Values -> Handles \cup {0}]
    /\ \A v \in Values :
         /\ Len(view.temp[v]) <= 4
         /\ \A i \in 1..Len(view.temp[v]) :
              view.temp[v][i] \in [kind : {"insert", "delete"},
                                   handle : Handles, marker : {"d", "m"}]
TypeOK ==
    /\ s.phase \in {"seed", "backfill", "mergeSeed", "begin", "publish",
                    "move", "reuse", "read", "probe", "prior", "statement",
                    "recheck", "statementRollback", "finish", "done"}
    /\ s.ddlStage \in {"writeOnly", "merging", "inapplicable", "public"}
    /\ ViewOK(s.db) /\ ViewOK(s.work) /\ ViewOK(s.base) /\ ViewOK(s.readView)
    /\ Len(s.versions) <= 3
    /\ \A i \in 1..Len(s.versions) : ViewOK(s.versions[i])
    /\ s.readTS \in 0..Len(s.versions)
    /\ s.oldSchema \in {"none", "merging"}
    /\ s.result \in {"none", "success", "warning", "duplicate", "missing"}
    /\ s.txn \in {"idle", "open", "observed", "committed", "rolledBack"}
    /\ s.firstHandle \in Handles \cup {0} /\ s.lastHandle \in Handles \cup {0}
    /\ s.removed \subseteq Handles /\ s.warnings \in 0..1
    /\ s.priorDone \in BOOLEAN /\ s.lookupDone \in BOOLEAN
    /\ s.ignoreChecked \in BOOLEAN /\ s.rollbackDone \in BOOLEAN
    /\ s.locksHeld \in BOOLEAN

ReadViewCoherent == s.readTS = 0 \/ s.readView = s.versions[s.readTS]
SchemaPinned == s.txn = "idle" \/ s.oldSchema = "merging"
CommitUsesCurrentRead ==
    s.txn # "committed" \/ (s.readTS = Len(s.versions) /\ s.locksHeld)
IndexMatchesRows ==
    s.ddlStage = "writeOnly" \/
      \A v \in Values :
        /\ Cardinality(Owners(s.db, v)) <= 1
        /\ (s.db.normal[v] = 0) <=> (Owners(s.db, v) = {})
        /\ (s.db.normal[v] # 0 => s.db.rows[s.db.normal[v]] = v)
StatementNotDurable ==
    (Len(s.versions) = 3 /\ s.txn = "open") => s.db = s.versions[3]
FailedStatementPreservesPriorWrites ==
    (s.txn = "committed" /\ s.result \in {"duplicate", "missing"}) =>
      /\ s.db = s.base
      /\ s.priorDone /\ s.db.payload[1] = 1
TransactionRollbackRestoresAll ==
    s.txn # "rolledBack" \/ s.db = s.versions[3]
LookupMatchesReadView ==
    ~s.lookupDone \/ s.firstHandle = Owner(s.readView, 1)

\* Independent SQL oracle: only the immutable statement input rows decide
\* the owner. The non-indexed payload includes the earlier successful write.
ExpectedResult ==
    IF Owner(s.base, 1) # 0 /\ SQLMode = "plain" THEN "duplicate"
    ELSE IF Owner(s.base, 1) # 0 /\ SQLMode = "ignore" THEN "warning"
    ELSE "success"
ExpectedRows ==
    LET owner == Owner(s.base, 1)
    IN IF SQLMode = "replace"
       THEN [h \in Handles |-> IF h = 3 THEN 1
                              ELSE IF h = owner THEN 0 ELSE s.base.rows[h]]
       ELSE IF owner = 0 THEN [s.base.rows EXCEPT ![3] = 1]
       ELSE s.base.rows
ExpectedPayload ==
    LET owner == Owner(s.base, 1)
    IN IF SQLMode = "replace"
       THEN [h \in Handles |-> IF h = 3 \/ h = owner THEN 0
                              ELSE s.base.payload[h]]
       ELSE IF SQLMode = "ondup" /\ owner # 0
            THEN [s.base.payload EXCEPT ![owner] = @ + 1]
            ELSE IF owner = 0 THEN [s.base.payload EXCEPT ![3] = 0]
            ELSE s.base.payload
SQLResultCorrect ==
    s.txn # "committed" \/
      /\ s.result = ExpectedResult
      /\ s.db.rows = ExpectedRows
      /\ s.db.payload = ExpectedPayload
      /\ s.warnings = IF ExpectedResult = "warning" THEN 1 ELSE 0

\* A reachability run asserts the negation of the complete scenario below.
\* TLC must violate it after the relevant observation or committed outcome.
ScenarioCovered ==
    /\ s.phase = "done" /\ Len(s.versions) = 3 /\ s.oldSchema = "merging"
    /\ s.versions[3].rows[1] = 2
    /\ CASE SQLMode = "lookup" ->
               s.lookupDone /\ s.readTS = IF ReadMode = "old" THEN 1 ELSE 3
         [] FinishMode = "rollback" ->
               s.txn = "rolledBack" /\ s.priorDone /\ s.readTS = 3
               /\ s.result # "none" /\ s.base.payload[1] = 1 /\ s.work # s.db
         [] SQLMode = "ondup" ->
               s.txn = "committed" /\ s.priorDone /\ s.readTS = 3
               /\ s.base.rows[1] = 2 /\ s.result = "success"
               /\ (ReuseValue => s.base.rows[2] = 1 /\ s.firstHandle # 0 /\
                    s.db.payload[s.firstHandle] = s.base.payload[s.firstHandle] + 1)
         [] SQLMode = "ignore" ->
               s.txn = "committed" /\ s.ignoreChecked /\ s.priorDone
               /\ Owners(s.base, 1) = {} /\ Len(s.base.temp[1]) > 0
               /\ s.result = IF FixedLookup THEN "success" ELSE "warning"
               /\ s.warnings = IF FixedLookup THEN 0 ELSE 1
               /\ s.base.temp[1][Len(s.base.temp[1])] = Entry(EntryKind, 1, Marker)
         [] SQLMode = "replace" /\ ~FixedLookup /\ EntryKind = "insert" ->
               s.txn = "committed" /\ s.removed = {1} /\ s.lastHandle = 1
               /\ s.rollbackDone /\ s.result = "missing"
               /\ s.base.rows[1] = 2 /\ s.base.payload[1] = 1
               /\ s.db.payload[1] = 1
         [] SQLMode = "replace" ->
               s.txn = "committed" /\ s.removed = {2}
               /\ s.result = "success" /\ s.db.rows[3] = 1
               /\ s.db.rows[1] = 2 /\ s.db.payload[1] = 1
         [] OTHER -> s.txn = "committed" /\ s.priorDone /\ s.readTS = 3
NoScenarioReached == ~ScenarioCovered

=============================================================================
