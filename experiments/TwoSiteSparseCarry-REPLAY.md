# Sparse integer carries (December 26, 2026)
Lean 4.37.1, standard axioms. Replay SparseIntegerLattice, BinaryCarryDigits,
TwoSiteBinaryCarry, TwoSiteActualCarry, TripleBinaryCarryBarrier,
AdaptiveSparseCarry, AdaptiveSparseRemainder after W897.

A certificate of an integer left inverse of the restricted coefficient
matrix forces all potentially fractional coordinates to be integers.
Consecutive dyadic quotient forms isolate binary digit rows. For any
two distinct positive integer weights, two binary digit rows have
determinant +1 or -1. Thus at most four selected power-of-two moduli
suffice to force a vector integral on a known two-site support, with
exact cleared mass and all other indicators integral. Unlike the fixed
four levels in the one-site result, these four moduli depend on the
weights of the two sites. The full actual-list vector transfer checks
all outside contributions before applying the local theorem.

For three sites, even all power-of-two quotient rows can fail: weights
3,2,1 (corresponding to reciprocal denominators 4,6,12 on grid 12),
each with indicator 1/2, pass every dyadic quotient check. Their mass
is 1/4, not 1, and this is a local obstruction, not a counterexample.
A non-dyadic modulus 3 rejects the triple. A tight gap fixture [2,5]
is also verified; fractions 3/5 and 2/5 at the middle sites give exact
unit mass with endpoints selected, but quotient carry C=4 fails.

For any known sparse support F, arbitrary distinct positive weights
permit exactly |F| adaptive thresholds W(i) (not necessarily dyadic):
the restricted quotient rows are triangular in decreasing weight
order. Lean verifies descending induction independently of ambient
interval cardinality and transfers to integer remainder checks.
This does not show an unknown fractional support becomes sparse, or
that globally compatible carry assignments exist or do not exist.
