# Almost-all prime thresholds via harmonic-subset entropy (Dec 23 2026)

This is an exploratory all-scale reduction, not a resolution of Erdős #287.
The continuous verified cutoff is unchanged. The entropy estimate is classical
Erdős #320 (Bleicher–Erdős; see Bettin–Grenié–Molteni–Sanna, arXiv:2509.10030
for discussion and improved lower bounds). The application here combines it
with the large-prime congruence of the #287 representation.

Let M be the maximum denominator, K an integer, T=ceil(M/K), and
D=lcm(1,...,K). For each occupied prime p>=T, the nonempty set of its
cofactors is contained in [1,K]; the modular row condition says p divides
the corresponding positive integer numerator D*sum(1/j). If all such
numerators are <T^r, each has at most r-1 distinct prime divisors >=T.
Consequently there are at most (r-1)F(K) occupied prime rows, with F(K)
the number of DISTINCT reciprocal subset sums (including zero). There
are at most K(r-1)F(K) sites in these rows. This bound is formalized in
EntropyExceptional.lean; multiplicity permits K beyond O(log M).

To bound F(K), set y=floor(K/log K) for sufficiently large K. Split into
denominators whose prime factors are all <=y, and separate rows for each
prime p>y. Since y>sqrt(K), the latter rows are disjoint. The smooth
part has denominator dividing D_y=product_{p<=y} p^floor(log_p K);
its sum is in a grid of at most D_y H_K+1 values. By Chebyshev bounds
log D_y=O(K/log K). The other rows comprise at most
O(K loglog K/log K) sites, so log F(K)=O(K loglog K/log K).
More precisely the prime number theorem yields the upper coefficient
log 2+o(1). The elementary multiplicative recursion is stronger:
F(K) <= (D_y H_K+1) product_{p>y}F(floor(K/p)).
Dyadically grouping K/p and substituting the first bound yields
log F(K)=O(K/log K * (log_3 K)^2), where log_j is j-fold iteration
of natural log. Further iteration gives fixed-depth improvements, or
use the classical Bleicher–Erdős bounds directly. The finite recursion
itself is proved unconditionally in EntropyPartition.lean; the analytic
estimate is a paper argument using prime-counting estimates, not a
Lean-certified asymptotic. The related lower bounds in arXiv:2509.10030
exclude O(K/log K) for F(K)'s logarithm.

For instance, K=o(log M log_2 M/(log_4 M)^2) gives only M^{o(1)}
exceptional sites (r=O(1+K/log M), and log K=o(log M)). This lowers the
threshold M/K by an unbounded factor compared with fixed multiples
of log M, for almost all prime rows. It does NOT ensure any specific
prime row or an adjacent pair at every scale. That correlation problem
remains open; even the smaller threshold is still near M/log M.

entropy_threshold_exact.py computes an exact integer upper bound by
recursive partitions, using H_K<=1+ceil(log_2 K). At the current W108
endpoint, K=26000 gives r=4 and exceptional site upper bound B with
B^10<M^9. This is an arithmetic experiment (Python exact integers),
not a Lean-checked instance or an actual new cutoff. The count includes
all possible subsets and hence ignores the gap requirement. The
floating log experiment entropy_threshold.py is exploratory only.
