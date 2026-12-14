# Fast Add Index TLC models

Aligned with [pingcap/tidb#74429](https://github.com/pingcap/tidb/pull/74429)
at commit `3a0ed3a10fa7c7dee36d89bd75cde795fd87d5b1`.
The original core and retained-entry witnesses preserve that baseline. The SQL
and history/DML suites below also check the local minimal fix, selected by
`FixedLookup = TRUE`, alongside the original behavior. The focused different-handle
and mixed-history suites check remaining behavior with the source lookup.

The retained-entry witnesses below expose false-duplicate and wrong-owner
lookups in this PR revision. Passing the earlier structural checks does not
establish duplicate-lookup correctness.

`FastAddIndex.tla` uses `Clients == Nodes \X Sessions`: each node has every
listed session. The bounded configurations below are intended to be run from
`DDL/` with a Java 21 runtime and a `tla2tools.jar` on the classpath:

```sh
cd DDL
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSmoke.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUnique.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUniqueValues.cfg FastAddIndex.tla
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

For a temporary insert, duplicate lookup returns its current handle and ignores
the normal entry, even when that entry is newer. Index creation rejects every
returned duplicate handle, including the candidate row's own handle. For a
delete naming a different handle from the normal owner, lookup checks whether
the normal owner's row still exists.
`CurrentTempInsertWins` and `DifferentHandleDeleteChecksRow` check agreement with
these implementation branches; they are not independent SQL-correctness oracles.
`FastAddIndexUniqueValues.cfg` also permits value-changing updates, which the
one-value configs cannot express.

`FastAddIndex.tla` keeps one replay record per row/value and tracks the current
temporary key per unique value in `latestTemp`. A newer marker for another
handle supersedes an older `bDelete` during lookup. Processing a replayable
`b` record retires the whole temporary key for readers, including `d` or `m`
history for other handles. `WholeUniqueTempKeyRetired` checks that step. The
per-row/value records remain available for merge replay; the model does not
encode TiDB's full temporary-key record list or its atomic replay order. The
focused `FastAddIndexMergeHistory.tla` model below checks that atomic key cleanup.

The companion models below cover retained-entry lookup, merge history, rollback,
and SQL statement paths with focused bounds; they are not a combined state space.

## Retained temporary entries: current PR counterexamples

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
| `FastAddIndexRetainedEntryDNoOwnerWitness.cfg` | `[d]` | `RetainedEntryNoFalseDuplicate` violation. |
| `FastAddIndexRetainedEntryDWrongOwnerWitness.cfg` | `[d]` | `RetainedEntryCorrectOwner` violation. |
| `FastAddIndexRetainedEntryMNoOwnerWitness.cfg` | `[m]` | `RetainedEntryNoFalseDuplicate` violation. |
| `FastAddIndexRetainedEntryMWrongOwnerWitness.cfg` | `[m]` | `RetainedEntryCorrectOwner` violation. |

Run from `DDL/`:

```sh
for scenario in DNoOwner DWrongOwner MNoOwner MWrongOwner; do
  java -Xmx2g -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -fp 0 -noGenerateSpecTE \
    -config "FastAddIndexRetainedEntry${scenario}Witness.cfg" FastAddIndexRetainedEntry.tla
done
```

Each run is expected to exit with code 12 and the named invariant violation.
A parser error, configuration error, deadlock, or a different violated property
does not establish the intended witness. These are current-code counterexamples,
not historical configurations with a fix disabled.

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
raw-key warning/skip path, and separates REPLACE's staged deletion, repeated
lookup, statement rollback, and transaction commit. An earlier successful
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
indexed value. That last case remains a separate defect; the local INSERT
lookup fix preserves the DELETE branch.

`FastAddIndexLookup.tla` contains the source lookup translation shared by these
companions. `FixedLookup` changes eligible INSERT records to use the normal key
and changes SQL IGNORE to consult duplicate semantics for temporary keys. It
does not change marker encoding or grant unconditional authority to DELETE
records. The row-based semantic oracles are in the consumers, not this helper.

## Different-handle `[b]` delete and ON DUPLICATE KEY UPDATE

`FastAddIndexDifferentHandleDML.tla` fixes a three-handle, two-value schedule.
While Running, handle 1 moves from value 10 to 20, handle 2 inserts and deletes
value 10, and the physical key retains `[b]` deletes. A Merging reader uses a
fresh coherent view before that key is merged. The source lookup can return
handle 1 for value 10 even though handle 1 now owns value 20. An `ON DUPLICATE
KEY UPDATE` statement then increments handle 1's non-indexed payload instead
of inserting handle 3. The independent row and statement oracles expose these
as separate violations:

| Case | Expected result |
| --- | --- |
| `premerge-different-delete-wrong-owner` | `WrongHandleNeverReturned` violation. |
| `premerge-ondup-updates-wrong-c` | `ODKUOutcomeCorrect` violation. |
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
| `mixed-b-post-delete-stale-h2` | B's `[b]` insert is overwritten by `[m]`; no replay retires the key, and the retained history causes a `PostDeleteNoOwner` violation. |
| `mixed-b-post-reuse-stale-h2` | After reuse, the retained history causes a `PostReuseCorrectOwner` violation. |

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
outcome was reproduced, including original-code and separately documented
remaining-bug witnesses; it is not a claim that all modeled code is correct.

The earlier two-manifest verification on 2026-12-14 matched 65 cases / 109
TLC runs: 44 exhaustive passes, 44 reachability witnesses, 18 original-code
stale-entry violations, two separate different-handle DELETE violations, and
one deliberate rollback fault. The default run now includes the focused
manifests above; use its `summary.json` for the current totals. These schedules
do not exercise rejected merges, even though publication requires a successful
merge and `RejectedMergeUnchanged` is checked.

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
an existing `b` marker. Failure publishes DeleteReorganization, preserving
Running marker writes. It models a repeated conversion in one DDL step, two
nodes loading the rollback schema independently, and removal after schema
sync. The historical toggles reproduce the previous DeleteOnly transition and
a second conversion that changes the first transition's schema version.

```sh
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollback.cfg FastAddIndexRollback.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollbackLegacyPhaseWitness.cfg FastAddIndexRollback.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -deadlock -config FastAddIndexRollbackDoubleConversionWitness.cfg FastAddIndexRollback.tla
```

The fixed config expects no violation. The legacy-phase witness must violate
`RollbackDMLWritesBackfillMarker` after one node loads DeleteOnly while another
has not. The double-conversion witness must violate `FirstTransitionStable`.
The existing `b` marker and the rollback DML marker represent different keys;
the model does not assume the old path erased the existing marker. It omits row
contents, delete-range GC, owner failover, and lease duration.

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
rows after `OldDML` and `CommitOld`. IGNORE checks raw temporary-key existence
and warns, so changing duplicate-handle lookup does not change its outcome.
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
worker. The rollback and SQL models use their stated focused schedules.
The `-deadlock` flag disables deadlock checking for companion models whose
completed scenarios intentionally have no enabled action. Core configurations
retain deadlock checking.
