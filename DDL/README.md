# Fast Add Index TLC models

`FastAddIndex.tla` uses `Clients == Nodes \X Sessions`: each node has every
listed session. The bounded configurations below are intended to be run from
`DDL/` with a Java 21 runtime and a `tla2tools.jar` on the classpath:

```sh
cd DDL
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSmoke.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexUnique.cfg FastAddIndex.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexSentinel.cfg FastAddIndexSentinel.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config FastAddIndexConcurrentWitness.cfg FastAddIndex.tla
```

| Config | Bound | Expected result |
| --- | --- | --- |
| `FastAddIndexSmoke.cfg` | 1 node, 1 session, 1 row, 1 value | No invariant violation. |
| `FastAddIndexUnique.cfg` | 1 node, 2 sessions, 2 rows, 1 value | No invariant violation. |
| `FastAddIndexSentinel.cfg` | 2 nodes, 1 session, including a negative node and session value | No invariant or assumption violation. The companion module checks that `NoClient` is outside `Clients`. |
| `FastAddIndexConcurrentWitness.cfg` | 2 nodes, 2 sessions per node, 1 row, 1 value | `FinishedIndexCorrect` is violated. |

The 2-node, 2-session configuration admits a modeled sequence in which a
WriteOnly transaction leaves a `bDelete`, then a lagging node commits an insert
using DeleteOnly schema. Snapshot ingest sees the restored row, but merge later
replays the delete. This is a **model counterexample**, not a confirmed TiDB
runtime defect. Before using it as evidence of a TiDB bug, verify that TiDB
allows the same commit and schema-sync ordering. When automating this expected
failure, match the `FinishedIndexCorrect` violation; a parser or configuration
error is not an acceptable result.
