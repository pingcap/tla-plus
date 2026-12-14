---------------------- MODULE FastAddIndexSQLLookupTest ----------------------
EXTENDS Integers, Sequences, FastAddIndexSQLLookup

None == 0
NoValue == 0
Rows == [h \in {1, 2, 3} |-> CASE h = 1 -> 2
                                [] h = 2 -> 1
                                [] OTHER -> NoValue]
Insert(h, m) == Record("insert", h, m)
Delete(h, m) == Record("delete", h, m)

History == <<Insert(1, "d"), Delete(2, "b"), Delete(1, "m"),
             Insert(3, "b"), Insert(2, "m")>>
ExpectedFiltered == <<Delete(1, "m"), Insert(3, "b"), Insert(2, "m")>>

VARIABLE step
Init == step = 0
Next == (step = 0 /\ step' = 1) \/ (step = 1 /\ UNCHANGED step)
Spec == Init /\ [][Next]_step

FilterKeepsLastPerHandle ==
    step # 1 \/ FilterHistory(History) = ExpectedFiltered
PhysicalCurrentRecord ==
    step # 1 \/ CurrentTemp(History, None) = Insert(2, "m")
EmptyHistory ==
    step # 1 \/
    /\ FilterHistory(<<>>) = <<>>
    /\ CurrentTemp(<<>>, None) = NoRecord(None)
EmptyHistoryFallsBack ==
    step # 1 \/
    /\ DuplicateHandle(5, 1, 1, <<>>, Rows, None, NoValue) = 1
    /\ DuplicateHandle(5, 1, None, <<>>, Rows, None, NoValue) = None
TempInsertWins ==
    step # 1 \/
    /\ DuplicateHandle(5, 1, 1, <<Delete(1, "d"), Insert(2, "b")>>,
                       Rows, None, NoValue) = 2
    /\ DuplicateHandle(5, 1, None, <<Insert(2, "b")>>,
                       Rows, None, NoValue) = 2
MergeInsertUsesNormal ==
    step # 1 \/
    \A ver \in 2..5 :
        /\ DuplicateHandle(ver, 1, 1, <<Insert(2, "m")>>,
                           Rows, None, NoValue) = 1
        /\ DuplicateHandle(ver, 1, None, <<Insert(2, "m")>>,
                           Rows, None, NoValue) = None
PreReorgInsertUsesReaderPhase ==
    step # 1 \/
    /\ \A ver \in {2, 3} :
         /\ DuplicateHandle(ver, 1, 1, <<Insert(2, "d")>>,
                            Rows, None, NoValue) = 2
         /\ DuplicateHandle(ver, 1, None, <<Insert(2, "d")>>,
                            Rows, None, NoValue) = 2
    /\ \A ver \in {4, 5} :
         /\ DuplicateHandle(ver, 1, 1, <<Insert(2, "d")>>,
                            Rows, None, NoValue) = 1
         /\ DuplicateHandle(ver, 1, None, <<Insert(2, "d")>>,
                            Rows, None, NoValue) = None
DifferentDeleteChecksRowExistence ==
    \* Row 1 exists with value 2, but the source lookup still returns it for 1.
    step # 1 \/ DuplicateHandle(5, 1, 1, <<Delete(2, "d")>>,
                    Rows, None, NoValue) = 1
DifferentDeleteSkipsMissingRow ==
    step # 1 \/ DuplicateHandle(5, 1, 3, <<Delete(2, "d")>>,
                    Rows, None, NoValue) = None
PriorOwnerDeleteHidesStaleNormal ==
    step # 1 \/
    \A marker \in {"d", "b", "m"} :
        DuplicateHandle(5, 1, 1,
            <<Delete(1, "b"), Insert(2, "b"), Delete(2, marker)>>,
            Rows, None, NoValue) = None
LatestOwnerRecordWins ==
    step # 1 \/
    /\ DuplicateHandle(5, 1, 1,
           <<Delete(1, "b"), Insert(1, "b"), Delete(2, "b")>>,
           Rows, None, NoValue) = 1
    /\ DuplicateHandle(5, 1, 1,
           <<Delete(1, "b"), Delete(1, "m"), Delete(2, "b")>>,
           Rows, None, NoValue) = 1
    /\ DuplicateHandle(5, 1, 1,
           <<Insert(1, "m"), Delete(1, "b"), Delete(2, "b")>>,
           Rows, None, NoValue) = None
PriorDeleteUsesReaderPhase ==
    step # 1 \/
    /\ \A ver \in {2, 3} :
         DuplicateHandle(ver, 1, 1, <<Delete(1, "d"), Delete(2, "b")>>,
                         Rows, None, NoValue) = None
    /\ \A ver \in {4, 5} :
         DuplicateHandle(ver, 1, 1, <<Delete(1, "d"), Delete(2, "b")>>,
                         Rows, None, NoValue) = 1
SameDeleteUsesSchemaMarker ==
    step # 1 \/
    /\ DuplicateHandle(2, 1, 1, <<Delete(1, "d")>>,
                       Rows, None, NoValue) = None
    /\ DuplicateHandle(5, 1, 1, <<Delete(1, "d")>>,
                       Rows, None, NoValue) = 1
    /\ DuplicateHandle(2, 1, 1, <<Delete(1, "m")>>,
                       Rows, None, NoValue) = 1
    /\ DuplicateHandle(5, 1, 1, <<Delete(1, "b")>>,
                       Rows, None, NoValue) = None
PublicIgnoresTemp ==
    step # 1 \/ DuplicateHandle(6, 1, 1, <<Insert(2, "b")>>,
                    Rows, None, NoValue) = 1
PreWriteOnlyUsesNormal ==
    step # 1 \/
    /\ DuplicateHandle(0, 1, 1, <<Insert(2, "d")>>,
                       Rows, None, NoValue) = 1
    /\ DuplicateHandle(1, 1, 1, <<Insert(2, "d")>>,
                       Rows, None, NoValue) = 1
    /\ DuplicateHandle(1, 1, None, <<Insert(2, "d")>>,
                       Rows, None, NoValue) = None
MissingNormalOwner ==
    step # 1 \/ DuplicateHandle(5, 1, None, <<Delete(2, "d")>>,
                    Rows, None, NoValue) = None
=============================================================================
