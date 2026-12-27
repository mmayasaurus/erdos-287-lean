# Exact fractional barrier and dyadic carries (December 26, 2026)
Replay TargetConditionedDual, SingleSiteConvexBarrier, GridConditionedCover,
SingleSiteCarry, SingleSiteDyadicCarries, DyadicReciprocalCarry,
SingleSiteCarryFixture, ProtectedEvenConvexBarrier after W892 dependencies,
with Lean 4.37.1. Only standard axioms are reported.

The target-conditioned dual may choose an unrestricted multiplier per
exact residual grid point, or an affine certificate covering a whole
target interval. The shared-grid cover theorem verifies the finite
reduction; it does not prove a uniform cover exists.

Even when every condition supported on a frozen high-site assignment is
satisfied, a protected even reserve may bracket the unit mass. Then two
integral gap-compatible masks differing by at most one denominator,
with identical frozen-site assignments, yield a convex mixture with
exact unit mass. Thus no linear inequality valid for all these masks can
reject that fractional mixture. This is conditional on compatible
high sites and the mass bracket; it does not assert an exact integral
sum-one list.

A new complementary result: if a fractional vector has at most one
noninteger coordinate, an integer quotient test with coefficient one
at that coordinate forces it integral. Four dyadic thresholds
(D/M)*2^k, k=0,1,2,3, suffice for every such site when the enclosing
denominator ratio is at most 8 and D is a positive common multiple of
the largest denominator and site denominator. Exact cleared mass and
integer remainder carry at each chosen threshold imply the quotient
test. This improves the number of carry tests for the one-site case
from arbitrarily many adaptive thresholds to four. It does not force
integrality for vectors with several fractional sites, nor establish
that every fractional feasible point is one-site.

Example [3,10], 9 omitted, optional sites 4 and 6: choose all of
3,5,7,8,10 and fraction 83/140 of site 6. This yields exact mass 1
and is a convex mixture of actual gap-safe masks; three thresholds
504,1008,2016 pass integer remainder checks, but threshold 252
fails (remainder 1773/5). Lean verifies the exact arithmetic.
