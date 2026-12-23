# Weighted defect chain
For antitone nonnegative edge weights, an opposite-parity pair of
forced omissions a,b forces cost at least w(b) on edges in [a,b).
Lean proves the sum of those lower costs over an arbitrary ordered
omission chain, preserving disjointness. With reciprocal edge weights,
this is sharper than the earlier count/M bound. In the upper-band
experiment at M=10^7 (conflicting omissions greedily discarded), the
weighted lower cost is approximately .00503558 vs .0042752, a
17.79% improvement in that lower cost. Numerical experiment only;
the general inequality itself is checked, not a new frontier.
