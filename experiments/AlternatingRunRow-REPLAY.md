# Conditional alternating-run row residues
Lean 4.37.1. A stretch of consecutive disjoint adjacent pairs, each
with exactly one selected site, must have its earlier-choice indicators
monotone: early then late would omit the two central adjacent sites.
If a switch traverses consecutive carriers of an odd prime power,
the cofactor contributions change in alternating signs. The recursive
positive cleared numerator of 1/c-1/(c+1)+... over n+1 consecutive
cofactors is at most their product excluding c, hence <=K^n when all
cofactors are <=K. If K<p and K^n<p, the difference is nonzero modulo p.
The checked signed-prefix identity and injectivity theorem apply to
all t+1 prefix counts when K^(t-1)<p. With a fixed outside contribution,
a target residue therefore admits at most one carrier-prefix count.
This identifies a contiguous interval of switch positions, not always
a unique position on the full run. The condition is sufficient, not
necessary; the modulo 5 collision on cofactors 1,2,3 is checked as well.
The Python scan tested 287553 eligible conditional rows without a collision.
No claim of a new whole-interval or infinite exclusion.
