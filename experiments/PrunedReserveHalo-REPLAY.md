# Exact halo accounting and pruned absorption reserves
Lean 4.37.1; standard axioms. Replay after W906:
HaloChainExact, HaloChainEndpointMass, PrimePoleTerminalGrid,
ActualPrimePoleGrid, EventuallyPrunedReserve, PrunedReserveMany,
PrunedReserveEndpointHalo, SparseHaloCapacity, PrunedReserveFiniteFixture.

Inspired by the halo lower bound in Open Math Agents PR #381918,
https://github.com/lefttosolve2/open-math-agents/pull/381918
(@MichaelWhittington-6; reported local Lean 4.33.1 verification of
occupied dyadic finite regime e≤100; asymptotic case remains open).
For a finite omission set O in the interior, its halo decomposes
disjointly into successors of all O and predecessors of exactly
those chain starts n with n−2 not in O. Thus |halo|=|O|+|starts|,
and arbitrary weighted sums are exactly additive on these two
sets, not double-counted. For a gap-safe mask the halo is forced
selected; additional anchors are charged only outside the halo.
The 5-hole, 3-chain example has 8 distinct neighbors. Sparse hole
upper mass remains at most 2|O|/(a−1), so sparse halo data alone
cannot supply a constant mass contradiction.

The absorption idea (Conlon et al. §4, cited in W906) encounters
a rigorous obstacle. The prime-pole numerator inequality applies
to every target whose reduced denominator divides K, not just
target 1. For fixed K, use the already verified eventual lower
count of primes in [H/2,H], H=floor(M/K). At sufficiently large
M, each such prime is larger than the fixed cofactor numerator
budget B_{2K}. Hence every selection with mass on the 1/K grid
must omit its K-multiple, whenever 2a<M. The theorem is unconditional
in sufficiently large M for each fixed positive K, and forces at
least sqrt(floor(M/K)) distinct missing multiples. For gap-safe
selections with K≥4, the resulting interior isolated omissions
force at least twice as many selected halo sites. This forbids
the complete-reserve version of W906, not a genuinely pruned
reserve. A viable exact absorber must work after compulsory
arithmetic omissions and protected-neighbor deletions.

Concrete arithmetic fixture M=300, K=2: prime 101 excludes 202
from a half-integral baseline, forcing 201 and 203 through the gap
rule. Prime 67 also excludes 201, so the interval [100,300] has
no gap-safe baseline with reciprocal sum on the half-integer grid.
This is a finite structural test within existing verified coverage.
The full conjecture remains open.
