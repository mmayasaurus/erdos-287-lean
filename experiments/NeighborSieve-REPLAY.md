# Neighbor presieve optimization

Given adjacent multiples b*q=a*p+1 or a*p=b*q+1, and gcd(r,b)=1,
r divides q iff r divides a*p±1. Lean verifies both orientations.
Precompute p mod every small prime, use inexpensive small-residue
arithmetic per cofactor, and fall back to q mod r when r divides b.
On 3900 feasible neighbors derived from W130's hub, the direct test
and new test had identical 2461 survivors, 4.05s vs 0.85s (~4.75x
faster neighbor presieve). End-to-end speed not established.
w131_double_search.py combines this trick with the previous affine
presieve; new random seed for separate trials.
