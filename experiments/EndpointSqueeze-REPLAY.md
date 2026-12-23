# Endpoint squeeze from distinct reciprocal sums

Croot, On unit fractions with denominators in short intervals,
https://arxiv.org/pdf/math/9904181 (pp. 2–3, Lemma 2), already
obtains the leading upper-bound correction for arbitrary exact
unit fraction sums. His constructive proof removes terms to smooth
denominators, then appends a sparse tail; it does not preserve
the gap condition.

A possible second-order refinement combines his argument with
Bleicher–Erdős, Denominators of Egyptian fractions II (1976),
https://old.renyi.hu/~p_erdos/1976-10.pdf, Theorem 3.
Let log_j be iterated natural logarithms. Take
Y=c log M log_2 M/(log_4 M)^2 for sufficiently small c>0.
For primes p>M/Y, cancellation is possible only when p divides
a positive integer from the common-denominator numerator set of
the first Y reciprocals. The published distinct-sum upper bound
log F(Y) ≤ (Y/log Y)(log_3 Y)^2 ensures F(Y)≤M^(1/3)
for sufficiently large M. Each numerator is exp(O(Y)) in size,
hence has O(Y/log M) prime factors above M/Y. Exceptional rows
carry negligible mass (O(M^(-2/3) polylog M)).
For the remaining disjoint rows, sum reciprocal weights of their
multiples in [αM,M], α=m/M bounded away from 0 and 1 by the
elementary gap/harmonic inequalities. The prime number theorem
with a classical remainder yields
(log(1/α) log Y+O(1))/log M, uniformly on compact α intervals.
One way is to sum over k≤αY first, using the harmonic sum in k
and the reciprocal prime sum on [αM/k,M/k]; k>αY adds O(1/log M).
The exact sum-one implies full harmonic mass minus this forced
mass is at least one, giving
m/M ≤ e^(-1)[1−(log_2 M+log_3 M−2log_5 M−O(1))/log M].
This refines the Croot first-order obstruction, not the conjecture.
Only the finite combinatorial arithmetic core is formalized here;
the analytic estimates are paper arguments using cited theorems.
Novelty of the second-order refinement is not established.

A matching limitation of this counting method is that distinct
subsets of primes in (Y/2,Y] already give distinct sums (reduce
after clearing denominators modulo one differing prime), so
log F(Y)≥(log2)(π(Y)−π(Y/2))≫Y/log Y. This observation is also in
Bleicher–Erdős; generalized isolated-weight injection is formalized.
Thus the global cardinality argument cannot extend Y far beyond
order log M log_2 M.

The finite omission-mass experiments use exact simple numerator
ceilings for primes p>M/Y, with Y chosen numerically, and exact
floor rational mass intervals. They do not test the asymptotic
refinement (the iterated-log regime is much larger).

Finite boundary-only test: for M=1,000,000, the plain rounded
harmonic constraints allow m>135334 and m≤367880. Adding the
weighted parity-chain cost and simple forced omission mass tightens
these necessary bounds to m>136128 and m≤291918 (integer rounding).
This is within known finite coverage and not an estimate of the
fraction of progress toward a proof.

Exact numerator-set test at M=10000, global cofactors 1..Y:
Y=8: 208 distinct numerator sums, 1018 of 1025 eligible primes
provably forbidden versus 890 by maximum-numerator test.
Y=12: 1856 numerator sums, 759 of 1084 forbidden despite zero by
the maximum-numerator test. This is a finite demonstration of the
extra information from distinct sums, not an asymptotic validation.
