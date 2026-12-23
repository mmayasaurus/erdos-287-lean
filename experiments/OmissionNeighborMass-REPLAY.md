# Both sides of a forced omission
Given a set of forced omitted sites and a gap-valid retained set,
every right/left neighbor in the interval is retained. Lean proves
the right-neighbor injection and the mass of the union of both
neighbor images is at most selected reciprocal mass. Taking the union
prevents overlapping charges when omitted sites are distance two apart.
Together with forced_omission_mass, this constrains the same omitted
set from both above and below. It adds a reusable valid inequality,
not a new full solution.
Finite experiment with m≈M/4, conflict-free subset of simple
large-prime omissions: at M=10^6, 124593 omissions force 226572
different neighboring sites and reciprocal mass at least
0.401092636879318719277169. This is a necessary lower bound but
below 1, so no contradiction, and these sizes are already covered.
