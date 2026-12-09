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
```

| Config | Bound | Expected result |
| --- | --- | --- |
| `FastAddIndexSmoke.cfg` | 1 node, 1 session, 1 row, 1 value | No invariant violation. |
| `FastAddIndexUnique.cfg` | 1 node, 2 sessions, 2 rows, 1 value | No invariant violation. |
| `FastAddIndexSentinel.cfg` | 2 nodes, 1 session, including a negative node and session value | No invariant or assumption violation. The companion module checks that `NoClient` is outside `Clients`. |
| `FastAddIndexConcurrent.cfg` | 2 nodes, 2 sessions per node, 1 row, 1 value | No invariant violation with current TiDB WriteOnly `d*` records. |
| `FastAddIndexConcurrentWitness.cfg` | Same bound, with pre-fix WriteOnly `b*` records | `FinishedIndexCorrect` is violated, reproducing the bug fixed by [pingcap/tidb#74297](https://github.com/pingcap/tidb/pull/74297). |

The witness enables `PreFixWriteOnlyBackfill` to model the behavior reported in
[pingcap/tidb#74282](https://github.com/pingcap/tidb/issues/74282): a WriteOnly
transaction leaves a replayable `bDelete`, then a lagging DeleteOnly transaction
restores the row. Snapshot ingest sees the row, but merge replays the delete.
Current TiDB instead writes `d*` records for WriteOnly transactions, which are
covered by the backfill snapshot and dropped during merge. All other configs
set `PreFixWriteOnlyBackfill = FALSE`. When automating the historical witness,
match the `FinishedIndexCorrect` violation; a parser or configuration error is
not an acceptable result.
