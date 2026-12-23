# Statistical gap-family constraints

This is a count bound, not a full proof of #287 or an extension to the
continuous cutoff.

An increasing list with fixed endpoints a,M and gaps <=2 is represented
by a subset of [a,M] with endpoints and no adjacent omissions. This
family is upward closed. For any set P of sites in the interval,
each member avoiding P generates 2^|P| distinct family members by adding
arbitrary subsets of P, and images from different avoiding members
are disjoint (delete P to recover the original member). Hence the
avoiding family has size at most 2^-|P| of the full family.
More generally the class matching a fixed membership pattern T
has size <= 2^-|P minus T| of the full family; summing all patterns of size
<=k gives a tail bound of
    2^-(|P|-k) * sum_{j=0}^k binom(|P|,j).
All these exact finite counting estimates are Lean-checked.

If p>M/2 is a selected prime, there is just one multiple p in the
list, so p divides the reduced denominator of its reciprocal sum.
Their product divides that reduced denominator, checked in Lean.
Thus the fraction of gap-valid sets having exact sum one is <=2^-|P|,
where P is the set of primes above M/2 in [a,M]. For a<=M/2, the
prime number theorem gives |P| asymptotic to M/(2 log M). In fact,
the tail bound with k=floor(|P|/10) is exponentially small since
binary entropy H(0.1)+0.1<1. The denominator bound for other lists
is therefore exponential in M. The PNT and asymptotic entropy steps
are not Lean-formalized; the finite bound is.

Combining with the preceding row-entropy method: let P have assigned
prime divisors >=T with at most K sites per row, and cofactor menu
cs. Put B=K(r-1)F(K) (or any upper bound), where all cleared nonzero
numerators are <T^r. Every exact unit-sum member contains <=B sites
from P. The finite exact_gap_entropy_count theorem gives a bound
on the fraction of candidate sets with sum one by the same tail
formula for k=B. No independence assumption on those sites is needed.

If K is the polylogarithmic menu size from the previous analysis and
B=M^{o(1)}, the large-prime site set has size ~M log K/log M over
a fixed positive-fraction interval (PNT; unique large factors).
This improves the exponent in the fraction bound, but still leaves
exponentially many candidate subsets in the worst case. It does not
show that any candidate actually sums to one or that there are none.

The exact Python DP counts illustrate the bound. M=100000, a=37000,
4459 prime sites above M/2: all gap-valid sets have ~10^13166.081
members; forbidding those primes leaves ~10^10764.269, still enormous.
No numerical claim here extends the verified cutoff.
