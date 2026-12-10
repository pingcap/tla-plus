----------------------- MODULE FastAddIndexSentinel -----------------------
EXTENDS FastAddIndex

\* TLC configuration files cannot use a negative integer inside a set.
NegativeNodes == {-1, 1}
NegativeSessions == {-1}

ASSUME NoClient \notin Clients

===========================================================================
