# Prouhet cells: neutral congruences vs exact denominator height
For an order-r binary Prouhet cell, n coprime to p and p|s,
the reciprocal difference is the r-fold finite difference with
strides s,2s,...,2^(r-1)s. Expanding 1/(n+js) in Z_p and using
Prouhet moments, v_p(delta)≥r*v_p(s). For p>max(r,2) this is
equality (leading degree-r moment ±r!*2^(r(r-1)/2) is a unit).
Thus fixed prime-power congruences can be preserved with sufficiently
divisible strides and coprime anchors, conditional on a compatible
base bracket. The theorem does not supply that initial bracket.

The opposite obstacle is denominator height: for fixed offsets
and k=2^r sites of order M, pairwise gcds divide their differences.
Therefore their LCM is Θ(M^k). For any signed ±1 sum, cancellation
of that LCM by its numerator has no prime power greater than
the fixed span D: a prime power >D cannot divide two distinct sites,
so if present at top valuation its cleared term uniquely survives
modulo p. This restriction bounds the cancellation factor by
lcm(1,...,D). Consequently reduced denominator is Θ(M^k), even
though real error is Θ(M^(-r-1)). One cell cannot cancel a nonzero
residual of reduced denominator o(M^k). For many cells, this
local fixed-span bound no longer applies; unique maximal valuation
obstruction remains, requiring cross-cell arithmetic recurrence.

These general p-adic and asymptotic statements are paper arguments;
Lean checks the signed unique-term lemma and explicit order-two
numerator congruence. Exact experiments use s=210, anchors coprime
to 210, orders 2–4. At anchor 1000001, order 4 difference is
~2.964e-18, reduced denominator has 97 digits; its numerator is
divisible by modulus 1944810000 = 210^4, denominator coprime.
None has LCM cancellation in the nine samples.
Another exact survey checks 3000 cells (orders 2–4, s=6,
anchors 1000–1999). Max LCM cancellation factors are 9,5,315;
all divide lcm(1..span). This illustrates the bounded-cell-height
obstruction while allowing cancellation unlike the unit-anchor
examples. The asymptotic height bound remains a mathematical
argument, not a fully Lean-checked theorem here.
The neutral-central-bracket experiment explicitly constructs two
equal-cardinality gap-valid lists around 1 at M=1,000,000, differing
by a final order-three cell whose signed rational difference has
numerator divisible by 6^3 and denominator coprime to 6 (48 digits).
The pair therefore has the same 2/3-adic residue for that difference,
even though the full list may contain high powers of 2 and 3. The
exact rounding bounds put the reciprocal sums about 5.15e-18 above
and 2.74e-17 below 1. These lists do not necessarily satisfy the
target valuation constraints themselves; they show invariance, not
joint feasibility with an exact target.
Update: CellHeightCore now formalizes the entire arbitrary-list
LCM lower comparison: product(L) ≤ pairwiseGcdProduct(L)*lcm(L).
If every pairwise gcd≤D, product(L)≤D^(choose(length,2))*lcm(L)
with the pair-count defined recursively. Standard axioms only.
This checks the denominator-growth part of the paper argument at
the finite integer level.
