# Sparse joint feasibility, growing prime sets, and sieve reserve
Lean 4.37.1 staged checks against the existing checked dependencies, standard axioms only.

- JointSweepMassBudget: the final sweep removes at most one site per processed valuation layer beyond the high mask. Exact sparse feasibility iff high-support feasibility.
- JointGrowingPrimeBudget: explicit uniform size budget for a prime set that may vary with the interval (cardinality at most R, primes at most B). The threshold is 16 R (64 B^R R)^2 B^R. This does not establish that the high-support condition passes.
- JointSparseMassLoss: exact rational bound on mass removed from the full interval, namely number of omitted sites divided by smallest denominator. This does not force sum exactly 1.
- ClearedRowQuotientTransfer: transfer quotient residue equality between cofactor and global grids; p=13 example, different cards and masses but quotients 1199 and 875 congruent mod 81.
- JointSieveError, JointSieveDensity, JointSieveReserveBound: inclusion-exclusion with per-intersection counting errors bounded by 1 yields total error at most 2^r; product density lower bound 1/(r+1) for distinct moduli at least 2. The reserve bound is conditional on the intersection count estimates; proving the estimates for actual cofactor progression and replacing CRT step in joint sweep remain future work. These are not a proof of the infinite conjecture.
Replay these files in listed order (ClearedRowQuotientTransfer independently after RowQuotientParity) with existing dependencies and check the axioms logs.
