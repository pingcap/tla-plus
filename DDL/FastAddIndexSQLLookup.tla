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

\* INSERT records also carry their decoded handle. Stop at the latest record
\* for this owner, so a newer INSERT prevents an older DELETE from hiding it.
OwnerDeletedBeforeCurrent(history, owner, schemaVer) ==
    LET positions == {i \in 1..(Len(history) - 1): history[i].handle = owner}
    IN IF positions = {} THEN FALSE
       ELSE LET latest == CHOOSE i \in positions: \A j \in positions: i >= j
                record == history[latest]
            IN record.kind = "delete" /\
               (record.marker = "b" \/
                (record.marker = "d" /\ schemaVer \notin {4, 5}))

\* All inputs describe one coherent read view. normalOwner is the owner in
\* that view's normal index for value (or noHandle); rowValues is the row map
\* from the same view. A different handle's delete first consults the normal
\* owner's latest history, then falls back to row existence. History erased by
\* an older skip-check writer cannot be recovered from these inputs.
\* The value parameter labels this physical-key scope and is
\* intentionally unused by the source helper. Consumers can compare
\* rowValues[result] with value in an independent row-based oracle.
\* getKeysNeedCheck skips non-writable indexes. Schemas 2..5 probe the
\* temporary key and schemas 6+ use only the normal key.
DuplicateHandle(schemaVer, value, normalOwner, tempHistory,
                rowValues, noHandle, noValue) ==
    IF schemaVer < 2 THEN noHandle
    ELSE IF schemaVer >= 6 THEN normalOwner
    ELSE LET current == CurrentTemp(tempHistory, noHandle)
             normalKeyIsCurrent == current.marker = "m" \/
                 (current.marker = "d" /\ schemaVer \in {4, 5})
         IN IF current.kind = "insert"
            THEN IF normalKeyIsCurrent THEN normalOwner ELSE current.handle
            ELSE IF normalOwner = noHandle THEN noHandle
            ELSE IF current.kind = "delete" THEN
                IF current.handle # normalOwner THEN
                    IF OwnerDeletedBeforeCurrent(tempHistory, normalOwner, schemaVer)
                    THEN noHandle
                    ELSE IF rowValues[normalOwner] # noValue
                    THEN normalOwner ELSE noHandle
                ELSE IF normalKeyIsCurrent
                     THEN normalOwner ELSE noHandle
            ELSE normalOwner
=============================================================================
