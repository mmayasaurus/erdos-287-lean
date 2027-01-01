# Exact residual demand, including integral target
Lean 4.37.1 staged checks against the previously checked project dependencies.

Order: ChenResidualCrossFiberCount, ChenForcedResidualFiber, ChenCrossDemandResidualPrune, ChenDemandResidualUpper, ChenIntegralCrossFixture, ChenIntegralCrossDemandFixture, ChenDemandUniformExclusion.

The exact conditional count no longer assumes uniqueness of the two component masses or nonempty component fibers. A demanded neighbor and endpoint set reduces the complement to an exact residual subset-sum fiber on fewer sites; positive mass gives immediate bounds. The 3..15 example admits just one subset with both endpoints and sum 1, namely {3,4,6,10,12,15}. Both parity rows pass their internal gap tests, but cross-row demands already push the required mass above 1. The uniform exclusion theorem reduces an arbitrary interval to checking emptiness of demanded residual fibers for first-row patterns. The example lies within existing finite coverage and does not establish a uniform contradiction. The exact-count decomposition follows our earlier Chen-inspired factorization; the cross-row demand retains the original gap condition.
