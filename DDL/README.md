# Fast Add Index TLC models

Aligned with [pingcap/tidb#74429](https://github.com/pingcap/tidb/pull/74429)
at commit `84ff159a6978d87de8842efb3c909a3ef7f91af3`, including the
normal-owner history fix in `pkg/table/tables/index.go`.
Current models include reader-aware retained-INSERT lookup, semantic duplicate
checks for INSERT IGNORE, skipped-history cleanup, and DeleteOnly rollback.
The owner-history fix consults existing history for different-handle DELETEs
and preserves that history on unchecked unique writes, including INSERT IGNORE.
`FixedLookup = TRUE` selects this behavior in the SQL and history/DML suites; explicit
`FALSE` cases preserve the older lookup as historical controls. The core model
uses `PreFixRetainedTempInsertLookup = FALSE` for the current INSERT behavior.

Earlier different-handle DELETE counterexamples now pass: a surviving normal
owner whose row moved to another indexed value is excluded using its
latest temporary record. Historical lookup and erased-history controls retain
the wrong-row ON DUPLICATE KEY UPDATE violations.

`FastAddIndex.tla` uses `Clients == Nodes \X Sessions`: each node has every
listed session. The bounded configurations below are intended to be run from
`DDL/` with a Java 21 runtime and a `tla2tools.jar` on the classpath.
The Python runner requires a TLC version supporting `-noGenerateSpecTE`;
verification used TLC `2026.12.11.044615` (revision `308bdb6`):

```sh
cd DDL
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSmoke.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUnique.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUniqueValues.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexOwnerHistoryTest.cfg FastAddIndexOwnerHistoryTest.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSentinel.cfg FastAddIndexSentinel.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexConcurrent.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexConcurrentWitness.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexMergeDuplicate.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexMergeDuplicateWitness.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexRetainedDeleteWitness.cfg FastAddIndex.tla
```

| Config | Bound | Expected result |
| --- | --- | --- |
| `FastAddIndexSmoke.cfg` | 1 node, 1 session, 1 row, 1 value | No invariant violation. |
| `FastAddIndexUnique.cfg` | 1 node, 2 sessions, 2 rows, 1 value | No invariant violation. |
| `FastAddIndexUniqueValues.cfg` | 1 node, 1 session, 2 rows, 2 values | No invariant or action-property violation; covers updates that free an old indexed value for reuse. |
| `FastAddIndexOwnerHistoryTest.cfg` | Deterministic moved-owner and key-reuse schedule | No invariant violation; the earlier owner's delete prevents a false duplicate and permits reuse. |
| `FastAddIndexSentinel.cfg` | 2 nodes, 1 session, including a negative node and session value | No invariant or assumption violation. The companion module checks that `NoClient` is outside `Clients`. |
| `FastAddIndexConcurrent.cfg` | 2 nodes, 2 sessions per node, 1 row, 1 value | No invariant violation with current TiDB WriteOnly `d*` records. |
| `FastAddIndexConcurrentWitness.cfg` | Same bound, with pre-fix WriteOnly `b*` records | `FinishedIndexCorrect` is violated, reproducing the bug fixed by [pingcap/tidb#74297](https://github.com/pingcap/tidb/pull/74297). |
| `FastAddIndexMergeDuplicate.cfg` | 1 node, 2 sessions, 2 rows, 1 value; a read transaction can retain Merging schema | No invariant or action-property violation with the reader-aware lookup and skipped-history cleanup in [pingcap/tidb#74429](https://github.com/pingcap/tidb/pull/74429), including final index correctness, row uniqueness, and whole-key retirement. |
| `FastAddIndexMergeDuplicateWitness.cfg` | Same bound, with the pre-fix same-handle tombstone lookup | `ReinsertedDDeleteNoDuplicates` is violated: the old Merging transaction inserts a second row with the same value after a new session reinserts the deleted row. |
| `FastAddIndexRetainedDeleteWitness.cfg` | Same bound, with the fixed lookup and pre-fix skipped-history cleanup | `FinishedIndexCorrect` is violated: merge leaves a `bDelete` that later hides a live normal key from an old Merging reader. |

`FastAddIndexConcurrentWitness.cfg` enables `PreFixWriteOnlyBackfill` to model
the behavior reported in [pingcap/tidb#74282](https://github.com/pingcap/tidb/issues/74282):
a WriteOnly transaction leaves a replayable `bDelete`, then a lagging DeleteOnly transaction
restores the row. Snapshot ingest sees the row, but merge replays the delete.
Current TiDB instead writes `d*` records for WriteOnly transactions, which are
covered by the backfill snapshot and skipped during replay. All other core-model
configs set `PreFixWriteOnlyBackfill = FALSE`. When automating the historical witness,
match the `FinishedIndexCorrect` violation; a parser or configuration error is
not an acceptable result.

The merge-duplicate pair keeps a `dDelete` written before reorganization through
merge. A transaction first reads under Merging (`BeginReadTxn`), then another
session loads Inapplicable and reinserts the deleted row's value into the normal
index. The old lookup treated the `dDelete` as hiding that normal key. The fixed
lookup trusts the normal key for a ReadyToMerge or Merging reader; it also
trusts a normal key under an `mDelete` for earlier readers. A Running reader can still treat a
`dDelete` or `bDelete` as hiding a stale normal key. The model's
`MergingReaderSeesReinsert` invariant checks the lookup in that reachable
cross-version window. The historical witness checks the independent row-level
`ReinsertedDDeleteNoDuplicates` invariant and must reach `ChooseTxnWrite` and
`CommitTxn` for the old reader; a configuration or parser error is not evidence.

The retained-delete witness sets `PreFixSkippedTempCleanup = TRUE` to reproduce
the merge behavior before the cleanup fix in
[pingcap/tidb#74429](https://github.com/pingcap/tidb/pull/74429). Its TLC trace
starts with two rows sharing a value before the unique index exists. Running
deletes one row, leaving a `bDelete`; the backfill snapshot and ingest contain
only the other row. Merge sees the other row's live normal key and skips both
the delete replay and temporary-key deletion. After Inapplicable deletes that
row and reinserts the old handle, an earlier Merging reader misses the live
normal key under the retained `bDelete` and inserts a duplicate. Match the
`FinishedIndexCorrect` violation when checking this witness.
`FastAddIndexMergeDuplicate.cfg` sets the toggle to `FALSE`: merge still
preserves the other row's normal key, but retires the processed temporary
history before moving on.

For an `m` INSERT, or a `d` INSERT read in ReadyToMerge/Merging, duplicate
lookup uses the normal entry, including its absence. Other temporary-key reads
use the temporary handle; Inapplicable/Public readers use only normal keys. Index creation
rejects every returned duplicate handle, including the candidate row's own
handle, but can reuse a freed key while retaining temporary history. For a
delete naming a different handle from the normal owner, lookup first checks
that owner's latest earlier record. A `b` DELETE, or a `d` DELETE read before
ReadyToMerge, hides the stale normal key. A newer INSERT or authoritative DELETE
stops the search. Without such a pending delete, lookup checks whether the
normal owner's row still exists; it does not decode the row's indexed value.
`CurrentTempInsertWins`, `CurrentMergeInsertUsesNormalOwner`, and
`DifferentHandleDeleteChecksRow` check agreement with these implementation
branches; they are not independent SQL-correctness oracles.
`FastAddIndexUniqueValues.cfg` also permits value-changing updates, which the
one-value configs cannot express.

`FastAddIndex.tla` keeps one replay record per row/value and tracks the current
temporary key per unique value in `latestTemp`. A newer marker for another
handle becomes current without erasing the normal owner's pending delete.
Processing a replayable
`b` record retires the whole temporary key for readers, including `d` or `m`
history for other handles. `WholeUniqueTempKeyRetired` checks that step. The
per-row/value records remain available for merge replay; the model does not
encode TiDB's full temporary-key record list or its atomic replay order. The
focused `FastAddIndexMergeHistory.tla` model below checks that atomic key cleanup.

The companion models below cover retained-entry lookup, merge history, rollback,
and SQL statement paths with focused bounds; they are not a combined state space.

## Retained temporary entries: current regressions and historical witnesses

`FastAddIndexRetainedEntry.tla` extends the core model without changing its
transitions. It adds independent requirements based on row ownership after
merge, while a valid old transaction retains Merging schema:

- `RetainedEntryNoFalseDuplicate`: when no row owns a value, lookup must return
  no owner.
- `RetainedEntryCorrectOwner`: when a row owns the value, lookup must return
  that owner.

`CheckedMarker` selects `[d]` or `[m]` insert entries. `[d]` is written during
WriteOnly; `[m]` is written during ReadyToMerge/Merging. A retained entry can
outlive its owner because Inapplicable writers update only the normal index.
The four configurations keep all PR fixes enabled and use one node, two
sessions, two row handles, and one value. Each configuration checks one marker
and one requirement so an earlier violation cannot hide the other case.

| Config | Marker | Expected result on the current PR |
| --- | --- | --- |
| `FastAddIndexRetainedEntryDNoOwnerWitness.cfg` | `[d]` | No invariant violation. |
| `FastAddIndexRetainedEntryDWrongOwnerWitness.cfg` | `[d]` | No invariant violation. |
| `FastAddIndexRetainedEntryMNoOwnerWitness.cfg` | `[m]` | No invariant violation. |
| `FastAddIndexRetainedEntryMWrongOwnerWitness.cfg` | `[m]` | No invariant violation. |

Run from `DDL/`:

```sh
for scenario in DNoOwner DWrongOwner MNoOwner MWrongOwner; do
  java -Xmx2g -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -fp 0 -noGenerateSpecTE \
    -config "FastAddIndexRetainedEntry${scenario}Witness.cfg" FastAddIndexRetainedEntry.tla
done
```

These filenames are retained for continuity, but the current configurations
must now complete exhaustively without a violation. Their `LegacyWitness.cfg`
companions set `PreFixRetainedTempInsertLookup = TRUE` and must exit with code
12: the `NoOwner` cases violate `RetainedEntryNoFalseDuplicate`, and the
`WrongOwner` cases violate `RetainedEntryCorrectOwner`. A parser error,
configuration error, deadlock, or a different violated property does not
establish the intended historical witness.

The oracle assumes a current read observing the modeled committed rows. It does
not model per-session read timestamps or the complete `ON DUPLICATE KEY UPDATE`
execution with a non-indexed payload. The one-value wrong-owner witness checks
the incorrect lookup after ownership moves to another handle; it does not
reproduce the full two-value SQL schedule where the old owner remains alive.

## SQL results, read views, and history followed by DML

`FastAddIndexSQL.tla` uses two DML sessions, three handles, two indexed values,
and a non-indexed payload. The old transaction retains Merging schema while
the newer session moves a row to the other value and optionally reuses the
freed value. Rows, normal keys, and temporary keys are stored together in
three coherent logical read versions.

The model executes ON DUPLICATE using the returned handle, models IGNORE's
semantic duplicate check (or its historical raw-key warning/skip path), and
separates REPLACE's staged deletion, repeated lookup, statement rollback, and
transaction commit. An earlier successful
payload update must survive a later failed statement but must disappear on
transaction rollback. Expected SQL results are computed independently from
the immutable statement input rows, including earlier transaction writes.

Old-timestamp cases check observations only. Mutating cases explicitly refresh
the current read after the newer writer finishes and exclude subsequent
conflicting writes. They model ordinary non-pipelined pessimistic RR with
in-place constraint checks; they do not simulate a general TiKV lock manager
or permit old snapshots to commit over newer row/index keys unchecked.

`FastAddIndexHistoryDML.tla` builds temporary histories through DML actions,
filters overwritten records, merges each physical key atomically, then deletes
or reuses the indexed value and performs another lookup. It includes mixed
`[d]`, `[b]`, `[m]` histories, same-handle overwrites, skipped replay, and a
pre-merge different-handle delete whose normal owner still exists at another
indexed value. That case now passes with the PR's owner-history fix; its
historical lookup control still violates the independent owner oracle.

`FastAddIndexLookup.tla` contains the source lookup translation shared by these
companions. `FixedLookup = TRUE` uses the current PR's normal-key lookup for
eligible INSERT records, semantic temporary-key duplicate checks for IGNORE,
and the owner-history fix. Current IGNORE writes append to the existing
history instead of discarding earlier records.
It does not change marker encoding or grant unconditional authority to DELETE
records. The row-based semantic oracles are in the consumers, not this helper.

## Different-handle `[b]` delete and ON DUPLICATE KEY UPDATE

`FastAddIndexDifferentHandleDML.tla` fixes a three-handle, two-value schedule.
While Running, handle 1 moves from value 10 to 20, handle 2 inserts and deletes
value 10, and the physical key retains `[b]` deletes. A Merging reader uses a
fresh coherent view before that key is merged. The earlier PR revision returned
handle 1 for value 10 even though handle 1 now owns value 20, causing ON DUPLICATE KEY
UPDATE to increment the wrong payload. The current PR sees handle 1's earlier
delete and inserts handle 3. Independent row and statement oracles check both
plain and IGNORE intermediate writes:

| Case | Expected result |
| --- | --- |
| `premerge-different-delete-wrong-owner` | Exhaustive pass and `NoScenarioReached` reachability violation. |
| `premerge-ondup-updates-wrong-c` | Exhaustive pass and `NoScenarioReached` reachability violation. |
| `premerge-ignore-keeps-owner-delete` | Exhaustive pass and `NoScenarioReached` reachability violation. |
| `premerge-ignore-ondup-inserts-row3` | Exhaustive pass and `NoScenarioReached` reachability violation. |
| `premerge-ignore-erased-history-control` | `ODKUOutcomeCorrect` violation with `PreserveHistory = FALSE`. |
| `running-old-view-observation` | Exhaustive pass and `NoScenarioReached` reachability violation; the old Running view may legitimately return handle 1. |
| `postmerge-lookup-control` | Exhaustive pass and `NoScenarioReached` reachability violation. |
| `postmerge-ondup-inserts-row3` | Exhaustive pass and `NoScenarioReached` reachability violation. |

The pre-merge key is intentionally unmerged. The fresh reader models a
non-pipelined pessimistic RR statement after the newer writer finishes and
holds abstract `FOR UPDATE` locks until commit. The old view is observation
only. These checks do not model a general lock manager or reproduce a live
TiDB execution.

## Mixed `[d]`, `[b]`, and `[m]` histories after DML

`FastAddIndexMixedHistoryDML.tla` starts with an empty physical temporary key
and builds each record through bounded DML actions. It filters overwritten
records, merges the physical key atomically, publishes Inapplicable, then
deletes handle 2 and reuses value 10 at handle 3. A reader pinned to Merging
refreshes its coherent read view for each lookup.

| Case | Merge result and expected lookup result |
| --- | --- |
| `mixed-a-post-delete` | A's skipped `[b]` delete retires the whole key; exhaustive pass and `NoDeleteProbeReached` reachability violation. |
| `mixed-a-post-reuse` | The same retired key permits the new owner; exhaustive pass and `NoReuseProbeReached` reachability violation. |
| `mixed-b-post-delete-stale-h2` | B's `[b]` insert is overwritten by `[m]`; the retained key resolves against the absent normal key. Exhaustive pass and `NoDeleteProbeReached` reachability violation. |
| `mixed-b-post-reuse-stale-h2` | The retained `[m]` INSERT resolves to the new normal owner. Exhaustive pass and `NoReuseProbeReached` reachability violation. |

Each schedule uses one non-NULL indexed value and three handles. These are
finite checks of the modeled source lookup and merge rules, not a full MVCC,
lock, or SQL execution model.

Run from the repository root with Java 21:

```sh
python3 DDL/check_fast_add_index.py --jar /path/to/tla2tools.jar --jobs 2
```

Use `--java /path/to/java` to select the runtime, `--case d-ondup-fixed` for a
single scenario, or pass a particular `DDL/FastAddIndex*.cases.json` manifest.
By default, the runner selects the SQL, history/DML, different-handle DML,
and mixed-history DML manifests. `--output` accepts an empty directory;
otherwise the runner creates one. It stores generated TLC configurations,
exact commands, source hashes (including both lookup helpers), logs, and
`summary.json` there. Changed input hashes during a run fail verification.
All scenario definitions remain in this repository.

The runner requires exhaustive completion for passing cases and the exact
named invariant violation for expected witnesses. Every passing case also
runs an inverted scenario-specific reachability invariant: the lookup or
committed effect, required history, and relevant rollback events must actually
occur. A parser error, timeout, different violation, or unreachable scenario
fails the run. The deliberately broken statement-rollback control must fail
its preservation invariant. A successful runner result means every expected
outcome was reproduced, including original-code and fault-injection witnesses;
it is not a claim that all modeled code is correct.

Verification on 2026-12-14 matched all 77 cases / 133 TLC runs: 56 exhaustive
passes, 56 reachability witnesses, and 21 expected negative controls (18
historical stale-entry violations, one historical different-handle DELETE
violation, one erased-history violation, and one deliberate rollback fault).
The pinned PR head also matched all 34 standalone configurations: 20 exhaustive
passes and 14 expected witnesses, with no unexpected violations in either run.
The three former current-PR violations now pass, along with two new IGNORE
history-preservation cases. Separately, the core `UniqueValues` configuration
passed 3,843,953 distinct states, each current retained-entry configuration
passed 332,497 states, and the new owner-history regression passed 23 states
after failing before the fix. These schedules do not
exercise rejected merges, even though publication requires a successful merge
and `RejectedMergeUnchanged` is checked.

Check the source lookup helper independently from `DDL/`:

```sh
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock \
  -config FastAddIndexSQLLookupTest.cfg FastAddIndexSQLLookupTest.tla
```

This test must complete with no invariant violation. The default runner hashes
`FastAddIndexSQLLookup.tla` because both focused manifests import it; the
standalone test module and config are checked by the separate command.

## Multi-record temporary key cleanup

`FastAddIndexMergeHistory.tla` preserves the four cases in
`TestMergeTempIndexWorkerRetiresSkippedHistory`: skipped delete, skipped insert,
skipped multi-handle history, and replayed multi-handle history. It also covers
`d`-only, `m`-only, `b` overwritten by same-handle `m`, and mixed `d+b` or `b+m`
histories on different handles. `FilterOverwritten` keeps the last record per
handle in chronological order before `d/m` records are excluded from replay.

The merge of one physical temp key is atomic, including at batch size one.
If at least one replayable `b` record remains, the entire key is retired even
when every replay is skipped; otherwise the physical key remains. Both merge
workers follow this rule in PR #74429. The nine scenarios check the final
normal owner, replay count, whole-key retirement, and non-replayable history
retention separately.

```sh
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexMergeHistory.cfg FastAddIndexMergeHistory.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexMergeHistoryLegacyWitness.cfg FastAddIndexMergeHistory.tla
```

The fixed config must finish without a violation. The legacy config must
violate `SkippedHistoryRetired` after a skipped record leaves the temp key
behind. This companion model checks the physical key and replay count; the
larger `FastAddIndex.tla` model checks later DML and index correctness.

## Rollback from Running

`FastAddIndexRollback.tla` starts with a WriteReorganization/Running index and
an existing `b` marker. Current rollback publishes DeleteOnly, waits for schema
sync, then publishes DeleteReorganization and waits again before removing the
index. Rollback DML uses each node's loaded schema: DeleteOnly writes `d`, and
DeleteReorganization/Running writes `b`. Both preserve the earlier key's marker.

The model includes repeated conversion in one DDL step. The guard preserves
the first transition's schema version. Without it, reconverting unchanged
DeleteOnly metadata returns zero and loses the recorded step-outcome version.
`PreserveRunningPhase = TRUE` separately selects the earlier PR revision's
direct DeleteReorganization transition; the current config sets it to FALSE.

```sh
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollback.cfg FastAddIndexRollback.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollbackLegacyPhaseWitness.cfg FastAddIndexRollback.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollbackDoubleConversionWitness.cfg FastAddIndexRollback.tla
```

The current config expects no violation, checking the initial DeleteOnly state,
marker selection, preserved first version, and synchronization before removal.
The legacy-phase witness must violate `CurrentRollbackStartsDeleteOnly`.
The double-conversion witness must violate `FirstTransitionStable` when the
step-outcome version becomes zero. These controls check source alignment and
version preservation; the earlier rollback phase is not itself claimed to be a
SQL-correctness defect. The model omits row contents, delete-range GC, owner
failover, and lease duration.

## INSERT, IGNORE, ON DUPLICATE KEY UPDATE, and REPLACE

`FastAddIndexDML.tla` fixes the three-row schedule from PR #74429: a pre-reorg
delete leaves a `d` tombstone, a transaction reads under Merging, and a newer
session reinserts the deleted row under Inapplicable. The old transaction then
executes a statement and commits or rolls back separately. The fixed lookup
must leave rows `<<1, 2, 0>>` for IGNORE, `<<3, 2, 0>>` for ON DUPLICATE KEY
UPDATE, and `<<0, 2, 1>>` for REPLACE, where zero means no row. Plain INSERT
reports a duplicate; its explicit transaction can still commit without changing
the rows or index.

```sh
for mode in Plain Ignore OnDuplicate Replace HistoricalWitness HistoricalIgnore HistoricalOnDuplicate HistoricalReplace; do
  java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config "FastAddIndexDML${mode}.cfg" FastAddIndexDML.tla
done
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexDMLFailedCommitWitness.cfg FastAddIndexDML.tla
```

The four fixed configs and `HistoricalIgnore` expect no violation. The other
historical configs must violate committed uniqueness or their expected final
rows after `OldDML` and `CommitOld`. Current IGNORE resolves the duplicate
handle; historical IGNORE checks raw temporary-key existence. Both skip the
candidate in this focused schedule because the restored value has a live owner.
The broader SQL suite checks freed values where their outcomes differ.
`FailedCommitWitness` must violate `NoFailedStatementCommit` after a duplicate
plain INSERT followed by a COMMIT that preserves the rows and index.
ON DUPLICATE KEY UPDATE and REPLACE use the changed handle lookup. This model
does not cover arbitrary SQL values, additional unique indexes, or general
TiKV commit conflicts.

## Verification limits

These are finite safety checks, not an unbounded correctness or liveness proof.
The core merge model abstracts the physical record list and atomic replay;
the focused history model checks that contract separately. Cleanup covers keys
processed by the updated worker, not ranges already checkpointed by an older
worker. Likewise, the lookup fix cannot reconstruct temporary history already
erased by an older unchecked writer; the erased-history control documents this
limit. The rollback and SQL models use their stated focused schedules.
The `-deadlock` flag disables deadlock checking for companion models whose
completed scenarios intentionally have no enabled action. Core configurations
retain deadlock checking.
