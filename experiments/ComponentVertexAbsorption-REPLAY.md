# Alternating-component vertex carries and one-unit absorption
Lean 4.37.1, standard axioms. Replay after W903: AlternatingCarryComponents,
CarryFirstFractionalCut, AlternatingComponentFixture,
AlternatingComponentDirection, CarryPrefixBranching, OneUnitAbsorption,
OneUnitAbsorberTransfer, OneUnitCapacityConsequence, ComponentVertexRank,
GapVertexPerturbation, FiniteSlackMargin, TightComponentVertexBound,
ComponentLabelsVertex, ComponentVertexFixture.

The tight neighboring-gap equations propagate a component's parameter
through an arbitrarily long alternating run. If each nonrepresentative
fractional coordinate equals an earlier representative or its complement,
one integer quotient carry at each representative's weight forces the
entire vector integral. The 9-site fixture has 6 potentially fractional
sites in 2 runs, requiring only 2 representative tests.

A first-fractional cut is always available at the first unresolved
weight. The integer floor/ceiling split removes that fractional point
and preserves all integral candidates. Ordered prefix branching forces
one more indicator integral at each stage; no claim of a uniform branch
count or polynomial-time solution is made.

For explicitly labeled tight components, an extreme point constrained
by r exact equality rows has at most r independent fractional components.
The proof constructs a nonzero compressed nullspace direction, lifts it
to the original sites, finds a common positive rational slack step and
produces distinct feasible points whose midpoint is the original point.
The component labels must satisfy the checked geometric conditions;
this does not automatically supply a sparse optimum for the full mixed
integer problem. A concrete two-run fixture cannot be a vertex with
only one equality.

Inspired by Conlon, Fox, He, Mubayi, Pham, Suk and Verstraëte,
“A Question of Erdős and Graham on Egyptian Fractions”, §4,
https://arxiv.org/html/2404.16016v2. The project's multiple-reserve capacity
lemma bounds the unscaled reciprocal mass of multiples of K in [a,b] by
log(b/a)+K/a. Below 2, a positive feasible residual on the grid 1/K must
be exactly 1/K. A cofactor sum-one absorber on the protected even multiple
reserve would then close the original exact sum, by the verified
conditional transfer. The required grid, positive residual, protected
reserve and cofactor absorber are not established uniformly. This is
not a construction of a counterexample or a proof of the conjecture.
