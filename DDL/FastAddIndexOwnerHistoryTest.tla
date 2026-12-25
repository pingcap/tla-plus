-------------------- MODULE FastAddIndexOwnerHistoryTest --------------------
EXTENDS FastAddIndex

\* Backfill leaves owner 0's old normal key after it moves from value 1 to 2.
\* Handle 1 then inserts and deletes value 1. Its latest DELETE must not hide
\* the older owner-0 DELETE when lookup decides whether value 1 is available.
VARIABLE testStep
testVars == <<vars, testStep>>
Client == <<0, 0>>

TestInit == Init /\ testStep = 0
Advance(action) == action /\ testStep' = testStep + 1
TestNext ==
    \/ Advance(CASE testStep = 0 -> BeginTxn(Client, 0, 1)
                    [] testStep = 1 -> CommitTxn(Client, 0, 1)
                    [] testStep = 2 -> Publish(1)
                    [] testStep = 3 -> SyncNode(0)
                    [] testStep = 4 -> AckNode(0)
                    [] testStep = 5 -> Publish(2)
                    [] testStep = 6 -> SyncNode(0)
                    [] testStep = 7 -> AckNode(0)
                    [] testStep = 8 -> Publish(3)
                    [] testStep = 9 -> SyncNode(0)
                    [] testStep = 10 -> AckNode(0)
                    [] testStep = 11 -> TakeSnapshot
                    [] testStep = 12 -> IngestRow(0)
                    [] testStep = 13 -> IngestRow(1)
                    [] testStep = 14 -> BeginTxn(Client, 0, 2)
                    [] testStep = 15 -> CommitTxn(Client, 0, 2)
                    [] testStep = 16 -> BeginTxn(Client, 1, 1)
                    [] testStep = 17 -> CommitTxn(Client, 1, 1)
                    [] testStep = 18 -> BeginTxn(Client, 1, NoValue)
                    [] testStep = 19 -> CommitTxn(Client, 1, NoValue)
                    [] testStep = 20 -> BeginTxn(Client, 1, 1)
                    [] testStep = 21 -> CommitTxn(Client, 1, 1)
                    [] OTHER -> FALSE)
    \/ (testStep = 22 /\ UNCHANGED testVars)
TestSpec == TestInit /\ [][TestNext]_testVars

MovedOwnerFixture ==
    testStep = 20 =>
      /\ rows[0] = 2 /\ rows[1] = NoValue
      /\ <<0, 1>> \in normalIndex
      /\ tempIndex[<<0, 1>>] = "bDelete"
      /\ CurrentTemp(1, 1) = "bDelete"
MovedOwnerDoesNotBlockReuse == testStep = 20 => VisibleOwners(3, 1) = {}
ReuseKeepsBothRows == testStep = 22 => rows[0] = 2 /\ rows[1] = 1

=============================================================================
