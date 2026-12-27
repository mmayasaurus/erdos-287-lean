# Logarithmic reserve obstruction and robust absorption transfer
Lean 4.37.1; standard axioms. Replay after W912: GrowingPoleBudget,
ProtectedMultipleDensity, PrunedDenseAbsorber, LogGrowingReserve,
PrunedReserveAffineCount, RobustReserveEffectiveLoss,
EffectiveDensityGapTransfer, ScaledIntervalDensity, InteriorRobustAbsorption,
LogarithmicReserveScale, GrowingReserveElementary, EffectivePrimeHitCounting,
NeighborHitMinus, NeighborPrimeCountReduce, NeighborMinusPrimeCount.

The complete-reserve prime-pole obstruction from W912 now has a
quantitative growing-K form. The Mathlib Chebyshev bound
psi(m)≤(log4+4)m implies poleBudget(m)≤m exp((log4+4)m).
The checked inequalities in LogarithmicReserveScale permit a
logarithmically growing K under explicit scale conditions, with
all top half-pool prime multiples forced absent. No unproved analytic
input is assumed here.

Liu and Sawhney, “On further questions regarding unit fractions”,
Theorem 1.3, https://arxiv.org/html/2404.07113v1, supplies a robust
exact unit sum in subsets of [1,N] of size ≥(1−1/e+epsilon)N for
sufficiently large N. The theorem itself has not been formalized here.
We verified the finite transfer conditional on this external theorem:
actual interior cofactor interval has at most two rounding/endpoint
losses, and after pruning sites and immediate neighbors, only the
effective hits (not the total number of forbidden original sites)
matter. If the remaining density threshold holds and baseline
holes are separated with protected endpoints and positive residual
on the 1/K grid below 2/K, the robust cofactor subset supplies an
exact gap-safe omission to reach unit mass. This is a conditional
route to a counterexample, not a claimed counterexample.

For high prime p>M/polylog M and K smaller than p, direct K-multiple
hits require p dividing the cofactor. Neighbor hits reduce exactly
to bounded cofactor t and residue-class constraints tp≡±1 mod K;
both signs have injective witness-counting reductions. These are
finite inputs for a potential Brun–Titchmarsh count, not a verified
uniform analytic estimate. Proper prime powers require separate
counting; compulsory omissions might be adjacent; exact aligned
terminal baseline is still unproved. Thus dense absorption may be
available after sparse effective pruning, but does not settle #287.

A separate affine cardinality-grid criterion detects a removable
mask impossibility even if pruning preserves the original LCM:
{12,20,30}→{12,20}, LCM60 preserved, one deletion target4/60 between
the two masses passes the denominator test but both integer weights
are odd. This fixture uses assumed pruning and cardinality.
