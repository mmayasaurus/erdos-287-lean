# Coupled row inclusions

A new reusable finite proof rule: a pair of required cofactors in one
prime-power row need not be jointly viable even if every cofactor is
individually viable. The unit sum forces the row's cleared numerator to
vanish modulo the base prime. If no allowed subset contains both required
cofactors, the gap rule can produce a contradiction from nonadjacent
omissions in other rows.

Example: maximum 28, minimum <13. Prime rows 13 and 11 exclude 13 and 22,
respectively. Their omission forces 14 and 21 retained. The 7-row has
cofactors 1..4; its nonempty allowed sets are {1,2,4} and {3,4}. Every
cofactor is individually viable, but 2 and 3 cannot coexist. Lean checks
the full implication in two_distant_omissions_28. This is an alternative
proof of an already covered endpoint.

Scalable conditional motif: Q=13^(t+1) and 5Q<=M<6Q, m<3Q-1.
The possible nonempty zero sums in the 13-row are {2,3,4} and {1,2,4,5}.
Thus omissions 3Q-1 and 5Q-1 would contradict joint inclusion of 3Q and
5Q. This is Lean verified for every t, but the two omissions are premises,
not guaranteed at all scales. The general rule is also verified.

The exact integer exploratory script coupling_motif.py finds 643
incompatibility motifs for K<=15 and p<1000 with every cofactor viable;
390 tested instances have individual omission witnesses at the required
neighbors (not all have new overall exclusion). The stricter experiment
coupling_scan.py checked M=8..2999 with lower span ceil(.38M).
It found no new exclusions once endpoints already excluded by adjacent
single-row omissions are removed. This is not evidence of a range
advance; the motif is a reusable alternative and may be useful in
conjunction with other rules.

Literature rotation: Chen, Recursive Entropy and Optimal Modular Coverage
of Harmonic Subset Sums, https://hexagonmath.org/pdf/2611.01291v1, independently
uses a similar entropy threshold and claims density-one zero-sum
exclusions below it, full modular coverage above a factor ~1.9996.
Treat the latter as a preprint claim, not verified here. Our elementary
finite entropy recursion remains valid independently; the result suggests
that simply raising a cofactor cutoff indefinitely is unlikely to work.
Chen's companion https://hexagonmath.org/pdf/2611.01294v1 studies removal
fractions for modular inverse zero-sum-free sets, a different condition
from the necessary zero-sum condition on selected rows.
