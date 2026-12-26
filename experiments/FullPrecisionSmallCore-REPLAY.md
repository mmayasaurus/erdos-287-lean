# Full-precision growing-prime reduction and endpoint exceptions

Lean 4.37.1 staged checks, standard axioms only.

FullPrecisionSmallCore integrates the high-core reduction and complete simultaneous prime precision. GrowingPrimeSmallCoreRate proves using mathlib PNT that for sufficiently large r, r watched primes ≤r² have an exact feasibility test on at most 2r(r−1)+2+4r(r²+2r+1) sites whenever M≥16^r. The statement is an equivalence, not a universal incompatibility assertion.

SeparatedTopCoreFeasible, TopSeparationCutoff and FullPrecisionSeparatedTop show that dropping every uppermost carrier while retaining other core sites suffices if the uppermost carriers are separated and avoid endpoints. TopCarrierEndpointCount gives a product-pool cardinality bound for exceptional endpoints; TopSeparationArithmeticBridge and FullPrecisionOutsideExceptions connect a precise conditional adjacent-power exclusion to actual simultaneous full-precision feasibility outside those exceptions. See TopPowerMatveevBridge.md for a paper-level proposed analytic application, not a Lean-verified application of Matveev. Neither this conditional theorem nor the paper argument guarantees exact reciprocal sum one.

ContactMenuDominance and ContactMenuAntichain verify exact feasibility preservation when retaining only maximal projected passing signatures; mass optimization and exact mass need additional information.

The full conjecture remains open. Replay source modules in dependency order with existing checked dependencies.
