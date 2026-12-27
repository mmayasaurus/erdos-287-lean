# Weighted neighboring-contact dual certificates (December 26, 2026)
Lean 4.37.1. Replay WeightedContactDual, WeightedDebt171, CompositeDebt171,
ForcedDebt171, ForcedDebt171Transfer, ForcedDebt171Control in that order
after the Window 887 dependencies. Each reports only the standard axioms.
For a gap-safe list, assign arbitrary nonnegative weights to adjacent pairs.
The total edge weight is at most the sum of charges of all selected endpoints.
Partition the sites into prime rows and core: independently certify a lower
bound on each group's signed cost, reciprocal mass times 1,000,000 minus
the charge. Add the total edge weight back. This is weak LP duality using
exact rational certificates, allowing overlapping edges and arbitrary weights.

The actual interval 26–171 has five modeled rows (17,19,23,29,31).
The first two fixtures use assumed anchors. The final fixture forces its
anchors using local arithmetic at additional primes (31,37,41,53,79,89,97),
then the gap rule; no assumed anchors remain. Its exact rational weighted
certificate proves a reciprocal mass lower bound above 1.024 under the
five row congruences and required anchors. The separate gap geometry test,
even with all nine omitted sites in the anchor certificate, admits a
list of mass below 1 (about 0.997864), so the combined arithmetic and
weighted bound yields more than those frozen-site geometry constraints.
The example is already within existing finite coverage. It is not an
all-scale proof. The numerical search used SciPy's floating LP to propose
integer edge weights; only exact rational Lean checks establish the result.
The JSON contains the exact candidate certificate data; no trust in LP
solver results is required. The search and certificate idea were developed
in parallel with investigations of weighted contact and complementary-core
bounds. The remaining problem is proving that analogous certificates
exist uniformly at unbounded scales. 
