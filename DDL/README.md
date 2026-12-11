# Fast Add Index TLC models

`FastAddIndex.tla` uses `Clients == Nodes \X Sessions`: each node has every
listed session. The bounded configurations below are intended to be run from
`DDL/` with a Java 21 runtime and a `tla2tools.jar` on the classpath:

```sh
cd DDL
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSmoke.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUnique.cfg FastAddIndex.tla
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
covered by the backfill snapshot and dropped during merge. All other core-model
configs set `PreFixWriteOnlyBackfill = FALSE`. When automating the historical witness,
match the `FinishedIndexCorrect` violation; a parser or configuration error is
not an acceptable result.

The merge-duplicate pair keeps a `dDelete` written before reorganization through
merge. A transaction first reads under Merging (`BeginReadTxn`), then another
session loads Inapplicable and reinserts the deleted row's value into the normal
index. The old lookup treated the `dDelete` as hiding that normal key. The fixed
lookup trusts the normal key for a Merging reader; it also trusts a normal key
under an `mDelete` for earlier readers. A Running reader can still treat a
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

`FastAddIndex.tla` keeps one replay record per row/value and tracks the current
temporary key per unique value in `latestTemp`. A newer marker for another
handle supersedes an older `bDelete` during lookup. Processing a replayable
`b` record retires the whole temporary key for readers, including `d` or `m`
history for other handles. `WholeUniqueTempKeyRetired` checks that step. The
per-row/value records remain available for merge replay; the model does not
encode TiDB's full temporary-key record list or its atomic replay order.

The companion models below cover the rollback and SQL statement paths from the
same PR with smaller, focused bounds; they are not a combined state space.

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
