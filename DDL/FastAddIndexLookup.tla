------------------------ MODULE FastAddIndexLookup ------------------------
EXTENDS Integers, Sequences, FiniteSets, TLC

\* Local unique, non-NULL keys. Zero denotes no row/owner, not SQL NULL.
Entry(kind, handle, marker) ==
    [kind |-> kind, handle |-> handle, marker |-> marker]

\* tablecodec.TempIndexValue.FilterOverwritten preserves survivor order.
FilterHistory(history) ==
    LET positions == [i \in 1..Len(history) |-> i]
        kept == SelectSeq(positions,
            LAMBDA i: \A j \in (i + 1)..Len(history):
                history[j].handle # history[i].handle)
    IN [i \in 1..Len(kept) |-> history[kept[i]]]

\* FetchDuplicatedHandleForTempIndexKey, including the original insert defect.
\* fixed changes only eligible insert records; the delete branch is preserved.
DuplicateOwner(normal, history, rowValues, readerMarker, fixed) ==
    IF Len(history) = 0 THEN normal
    ELSE LET current == history[Len(history)]
             normalAuthoritative == current.marker = "m" \/
                 (current.marker = "d" /\ readerMarker = "m")
         IN IF current.kind = "insert"
            THEN IF fixed /\ normalAuthoritative THEN normal
                 ELSE current.handle
            ELSE IF normal = 0 THEN 0
            ELSE IF current.handle = normal
                 THEN IF normalAuthoritative THEN normal ELSE 0
                 ELSE IF rowValues[normal] # 0 THEN normal ELSE 0

=============================================================================
