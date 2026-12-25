import PrimitiveSignedRow
open scoped BigOperators
/-! When touched arithmetic rows partition the changed denominator
sites, and each reconstructed row has exactly equal mass, summation
shows the whole component is mass-neutral. -/
theorem signed_component_neutral {R I : Type*} [DecidableEq R] [DecidableEq I]
    (rows : Finset R) (sites : R→Finset I) (A B : I→ℚ)
    (hp : ∀ r∈rows,∀ s∈rows,r≠s → Disjoint (sites r) (sites s))
    (h : ∀ r∈rows, (∑ i∈sites r,A i)=∑ i∈sites r,B i) :
    (∑ i∈rows.biUnion sites,A i)=∑ i∈rows.biUnion sites,B i := by
  have hd : (↑rows : Set R).PairwiseDisjoint sites := by
    intro r hr s hs hne
    exact hp r hr s hs hne
  rw [Finset.sum_biUnion hd,Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl h
#print axioms signed_component_neutral
theorem signed_component_mass_factors {R I : Type*} [DecidableEq R] [DecidableEq I]
    (rows : Finset R) (sites : R→Finset I) (A B : I→ℚ)
    (hp : ∀ r∈rows,∀ s∈rows,r≠s → Disjoint (sites r) (sites s))
    (h : ∀ r∈rows, (∑ i∈sites r,A i)=∑ i∈sites r,B i) (base : ℚ) :
    base+(∑ i∈rows.biUnion sites,A i)=base+∑ i∈rows.biUnion sites,B i := by
  rw [signed_component_neutral rows sites A B hp h]
#print axioms signed_component_mass_factors
