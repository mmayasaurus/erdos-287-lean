# Canonical omissions by increasing cardinality

For fixed endpoints a,M, take U=[a,M] and W=U minus the endpoints.
An allowed omission set O⊆W is independent (no consecutive sites).
The sum of the selected complement equals 1 iff
sum_{d∈O}1/d = sum_{d∈U}1/d - 1.

If such a set exists, choose one of maximum cardinality. Consider
A⊆O and an independent B⊆W of greater cardinality with exactly
the same reciprocal mass as A. Then (O minus A) must intersect
the closed neighborhood of B, otherwise replacing A by B preserves
independence, endpoints and mass, while strictly increasing the
omission count. This general rule is formalized.

Classical unit fraction splitting gives 1/n=1/(n+d)+1/(n+n²/d)
when n,d>0. Choose d|n² and both replacement sites strictly inside
the allowed interval, distinct and nonadjacent. For a maximum-omission
counterexample, omission of n requires an omitted blocker at one of
the replacement sites or its neighbors. Such constraints can connect
distant denominators. They are not guaranteed to produce contradiction.

In [ceil(.37 M),M], the split search found 2, 27, 313 distinct targets
at M=100,1000,10000. A random independent-set experiment starts with
100 samples per M; at M=10000 all 100 permit at least one legal
move and there were 1104 moves in total. These are not solutions
of the target harmonic deficit, simply demonstrations that the move
is nontrivial. A unit-propagation test found no extra contradictions:
full modular baseline already excluded M=10..1000; restricted
one/two-cofactor baseline left 5; prime-only upper-half baseline left
1692 of M=10..2000. No extra propagation in those surviving tests.
No continuous cutoff improvement.

Entropy barrier, from the even/odd partition: if F(K) is the number
of distinct reciprocal sums of arbitrary subsets of [1,K] and I(K)
is that number for independent subsets, every subset splits into
independent halves, hence I(K)≤F(K)≤I(K)^2. More strongly,
F(K)≤I(K)*F(floor K/2) by counting the even part via rescaling.
The entropy order is thus not smaller than that of arbitrary sums.
Furthermore independent sets {2u} and {3u,6u} have identical mass
for all positive u. The restriction alone does not eliminate collisions.
The even/odd decomposition is Lean-checked; the count argument is
elementary and stated here in prose.
