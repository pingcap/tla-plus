---------------------- MODULE FastAddIndexSQLLookup ----------------------
EXTENDS Integers, Sequences

\* Each physical temporary-key record has an operation, row handle, and
\* keyspace marker. Histories are chronological for one indexed value.
Record(kind, handle, marker) ==
    [kind |-> kind, handle |-> handle, marker |-> marker]
NoRecord(noHandle) == Record("none", noHandle, "none")

\* TempIndexValue.FilterOverwritten retains the last operation for each
\* handle, in chronological order. Marker selection happens afterwards.
FilterHistory(history) ==
    LET positions == [i \in 1..Len(history) |-> i]
        kept == SelectSeq(positions,
            LAMBDA i: \A j \in (i + 1)..Len(history):
                history[j].handle # history[i].handle)
    IN [i \in 1..Len(kept) |-> history[kept[i]]]

\* Unique-key lookup reads the current physical record, not the replayable
\* subset of FilterHistory. An empty key has no current record.
CurrentTemp(history, noHandle) ==
    IF Len(history) = 0 THEN NoRecord(noHandle)
    ELSE history[Len(history)]

\* All inputs describe one coherent read view. normalOwner is the owner in
\* that view's normal index for value (or noHandle); rowValues is the row map
\* from the same view. The source helper checks only row existence when a
\* different handle's delete is current, even if that row now owns another
\* value. The value parameter labels this physical-key scope and is
\* intentionally unused by the source helper. Consumers can compare
\* rowValues[result] with value in an independent row-based oracle.
\* Schemas 0/1 and 6+ use the normal key; schemas 2..5 read the temp key.
DuplicateHandle(schemaVer, value, normalOwner, tempHistory,
                rowValues, noHandle, noValue) ==
    IF schemaVer < 2 \/ schemaVer >= 6 THEN normalOwner
    ELSE LET current == CurrentTemp(tempHistory, noHandle)
         IN IF current.kind = "insert" THEN current.handle
            ELSE IF normalOwner = noHandle THEN noHandle
            ELSE IF current.kind = "delete" THEN
                IF current.handle # normalOwner THEN
                    IF rowValues[normalOwner] # noValue
                    THEN normalOwner ELSE noHandle
                ELSE IF current.marker = "m" \/
                        (current.marker = "d" /\ schemaVer \in {4, 5})
                     THEN normalOwner ELSE noHandle
            ELSE normalOwner
=============================================================================
