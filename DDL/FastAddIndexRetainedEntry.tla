-------------------- MODULE FastAddIndexRetainedEntry --------------------
EXTENDS FastAddIndex

\* Select the encoded marker value; the core names insert records dAdd/mAdd.
CONSTANT CheckedMarker
ASSUME /\ UniqueIndex
       /\ CheckedMarker \in {"d", "m"}

CheckedEntryKind == IF CheckedMarker = "d" THEN "dAdd" ELSE "mAdd"
ActualOwners(v) == {r \in Rows : rows[r] = v}
HasCheckedEntry(v) ==
    \E r \in Rows : CurrentTemp(r, v) = CheckedEntryKind

ActiveMergingReader ==
    \E c \in Clients :
        txnVersion[c] = 5 /\ txnRow[c] = NoTxn /\ txnValid[c]

\* After merge, an old Merging transaction can perform a current read.
\* The core abstracts that read as observing the current committed rows.
\* These requirements use rows as the oracle, independently of either index.
\* Current lookup resolves retained d/m inserts through the normal key here;
\* PreFixRetainedTempInsertLookup restores the historical stale-handle lookup.
RetainedEntryNoFalseDuplicate ==
    (stage >= 6 /\ ~ddlRejected /\ ActiveMergingReader) =>
      \A v \in Values :
        (HasCheckedEntry(v) /\ ActualOwners(v) = {}) =>
          VisibleOwners(5, v) = {}

RetainedEntryCorrectOwner ==
    (stage >= 6 /\ ~ddlRejected /\ ActiveMergingReader) =>
      \A v \in Values :
        (HasCheckedEntry(v) /\ ActualOwners(v) # {}) =>
          VisibleOwners(5, v) = ActualOwners(v)

=============================================================================
