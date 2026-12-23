# Central-regime approximation barrier

For each fixed alpha in (e^-2,e^-1) and integer R>=2, a paper
construction shows there are gap-valid lists of the same cardinality
with endpoints floor(alpha M), M, bracketing 1 within O_{alpha,R}(M^-R)
for all sufficiently large M (or exact equality, which would already
be a counterexample). This is NOT an exact solution.

Choose a fixed proportion of holes, respecting gaps by spacing them
two apart. The omitted target is log(1/alpha)-1. The left- and
right-packed hole sums have limiting masses
(1/2)log((alpha+beta)/alpha) and (1/2)log(1/(1-beta)), beta=2h/M.
A strict bracket exists by choosing beta between e^-2/alpha-alpha
and 1-e^2 alpha^2, both strictly inside [0,1-alpha].
Reserve tiny disjoint blocks for refinements, choosing each block's
hole count consistently; by continuity, the strict bracket
survives the reserved length perturbation.

A one-site slide changes the reciprocal sum by 1/(n(n+1)),
giving initial error O(M^-2). For r=2,...,R-1, use disjoint
buffered cells with offsets s*j, 0<=j<2^r; holes are one or
the other parity class of the binary digit sum of j (Prouhet
construction); s>=2 guarantees the gap condition. Both classes
have the same count. The even-minus-odd reciprocal difference
is the positive integral
    integral_0^1 t^(n-1) prod_{i=0}^{r-1}(1-t^(s 2^i)) dt
and is Theta_r(s^r/M^(r+1)) for fixed s. There are Theta(delta M/s)
disjoint cells, total tunability Theta(delta s^(r-1)/M^r).
Choose fixed s sufficiently large versus the previous step constant.
Flipping cells one by one crosses the residual; retain the last
state below, then refine with the next order. The last bracket
has distance from 1 O(M^-R), no exact-equality assertion.

Lean checks the elementary one-hole slide and two-hole Prouhet
cell difference. The multiscale analytic construction is not
Lean formalized here. We use known finite-difference/Prouhet ideas;
world novelty not asserted.

The accompanying exact integer rounding experiment at M=10^6,
m=300000, 90378 holes, found two valid lists bracketing 1, one below
1 by at least 2.867e-20, the other above by ~1.566e-18. Both bounds
use Q=10^70 and floors Q/d; upper error ≤ N/Q. No claim of exact sum.
This shows why geometry plus ordinary approximation cannot by itself
yield a uniform polynomial separation in the central regime.
The fourth-order cell refinement also succeeded in a second experiment
at M=10^6 with 89276 holes (610725 selected sites). Certified
rounded errors lie within approximately 1.202e-19 above and 6.169e-20
below. A bounded trial of fifth-order cells at this same finite scale
did not succeed; this does not contradict the fixed-order asymptotic.
The source logs report that failure.
