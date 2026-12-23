# Quantitative defect pressure

A selection with no adjacent omitted integers has an adjacent retained
pair ("defect" relative to strict alternation) between any two omitted
integers of opposite parity. Lean verifies the alternation invariant
and proves that a whole ordered list of omissions forces at least its
count of opposite-parity changes worth of distinct defects.

Paper consequence using an established external theorem (not formally
verified): Fix a hypothetical representation, min m max M. The upper
band [.8M,.9M] lies inside its span for all sufficiently large M,
since m≥.8M would make the harmonic sum <1. All primes p there and
twice-primes 2q there must be omitted: only p or q,2q can carry the
respective large prime factor and the nonempty cleared residues are
nonzero. Zaccagnini, Acta Arith. 84 (1998), 225–244,
https://doi.org/10.4064/aa-84-3-225-244 gives primes in almost all
short intervals of length about X^(1/6). In the upper band take
h=C M^(1/6) and Ω(M) starts with an odd prime in [n,n+h] and an
even twice-prime in [n+2h,n+3h]; bad starts are o(M) (also at
half-scale). Each good interval demands a defect, a given defect
accounts for O(h) starts, so D≫M^(5/6). The more elementary
Baker-Harman-Pintz theorem gives D≫M^.475 by disjoint short blocks.
Li arXiv:2407.05651v6 claims exponent 1/21.5+epsilon for almost-all
intervals, suggesting D≫M^(1-1/21.5-epsilon), not used as established.

For exact S=1, x_i+x_(i+1)=1+z_i with the excess z_i=1 precisely on
a defect. Thus 2≥Σ[(1+z_i)/(i+1)]≥log((M+1)/m)-1/m+D/M.
Even D=0 implies m≫M. Rearrangement gives m≥e^-2 M+Ω(M^(5/6)),
excluding near-alternating patterns for all sufficiently large M,
not all hypothetical counterexamples. No novelty claim. The
analytic theorem and logarithmic manipulation are not Lean-checked.

At M up to 10^7, the actual forced set already has adjacent omissions
(no possible representation); after discarding conflicting sites
greedily, parity transitions still compel 42,752 extra gap-one edges
at M=10^7, exactly matched by independent DP. This is not a new
finite range; it demonstrates the global defect count.

DefectMass.lean formalizes the finite weighted inequality with
arbitrary monotone nonnegative weights (and the reciprocal case):
each double-retained edge contributes at least 1/M beyond the
single-cover harmonic baseline. Summing is exact over a finite
edge set. Charging the two edge sums to the full selected mass
and taking the analytic asymptotic are the paper steps above.
Update: defect_mass_one now proves the full finite global inequality
for exact reciprocal sum-one as well, using two injective charges into
the selected set. Only the analytic prime-interval and logarithmic
steps remain outside Lean.
