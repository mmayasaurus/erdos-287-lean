# Fractional cut obligations

Lean 4.37.1 checked six theorems in CutFractional and CutFractionalCounts, with only propext, Classical.choice, Quot.sound. Compile after CutGapJoint.

A hypothetical exact unit sum has to satisfy the ordinary adjacent-pair cover and carry each active prime-power denominator factor across the cut. A fractional price on each requirement, with sum of incident prices capped by each site's reciprocal, gives a rigorous lower bound. Overlap is allowed. More generally one can combine arbitrary local linear lower or upper inequalities, including modular-row counts, with the same accounting.

Example prefix [4,5], future sites 6 through 18: residual 11/20=0.55, exact fractional price certificate 573/1000=0.573. The strongest disjoint-requirement packing among the 12 gap edges and the two maximal prime powers 4 and 5 has value 419096/765765≈0.54729, computed by exhaustive enumeration, not Lean-checked. Thus fractional prices demonstrably improve the specified disjoint-packing relaxation; the fixture itself is within the existing finite exclusion and may be ruled out by other methods. The exact certificate in Lean only needs the power 4, not 5.

Search cut_fractional_search.py uses SciPy LP/MILP only to find candidate prices; floating results are NOT proof. It rounds prices downward and rechecks them as exact Fraction arithmetic. Four candidate examples found in 7801 seeded trials. The Lean fixture checks the certificate independently. The generic count and heterogeneous linear lemmas do not depend on finite bounds. These methods are instances of standard linear-programming dual accounting, not a novelty claim and not an extension of W203 or a proof for all scales.
