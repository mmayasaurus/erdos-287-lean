# Actual cofactor sieve
Lean 4.37.1 staged checks with existing checked dependencies, standard axioms only.
ResidueProgressionCount gives the exact count of a residue in any initial segment, and error strictly less than one relative to the ideal count.
CoprimeProgressionResidue applies CRT to a linear progression. ActualCofactorSieve combines all prime subset intersections with the verified inclusion-exclusion bound, and ActualSievedDigitPool transfers the result to actual interior denominators. JointActualSievedDigitStep gives the actual integer digit correction while preserving other prime precision and gap constraints, provided the reserve budget holds.
JointAffineMassGrid combines arbitrary local quotient grids and gives a gcd obstruction for their intersection. No universal obstruction or exact sum-one construction follows from these criteria.
Replay the source files in dependency order. Check standard axioms logs. Full conjecture remains open.

JointSievedIntegerBudget, JointSievedSweepStep, JointSievedSparseFeasibility, and JointSievedCutoff also passed. They close the full induction and yield the exact bounded test with a scale constant independent of the product of watched primes: A≥4p r for each watched p, K≥max((64Ar)^2,16A·2^r), M≥16rKA, where r is the prime set cardinality. High support at most rK; omitted count at most rK plus the valuation-layer count. No assumption of passing the high test is made in the equivalence, but actual feasibility requires that test to pass. The theorem does not conclude exact mass 1 or general exclusion.
