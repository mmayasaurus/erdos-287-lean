import CrootGridUnion
namespace Erdos287
open scoped BigOperators
noncomputable section
/-- Pairwise intersection checks do not suffice for three overlapping
rows. With all singleton and pair intersection grids certified,
the union grid is equivalent to the triple-intersection grid. -/
theorem croot_triple_union_grid_iff (A B C:Finset ℕ) (K:ℕ)
    (hA:(crootMass A).den∣K) (hB:(crootMass B).den∣K) (hC:(crootMass C).den∣K)
    (hAB:(crootMass (A∩B)).den∣K) (hAC:(crootMass (A∩C)).den∣K)
    (hBC:(crootMass (B∩C)).den∣K):
    (crootMass (A∪B∪C)).den∣K ↔ (crootMass (A∩B∩C)).den∣K:=by
  have hu: (crootMass (A∪B)).den∣K:=(croot_union_grid_iff A B K hA hB).mpr hAB
  rw [croot_union_grid_iff (A∪B) C K hu hC]
  have he:(A∪B)∩C=(A∩C)∪(B∩C):=by ext n; simp; tauto
  rw [he,croot_union_grid_iff (A∩C) (B∩C) K hAC hBC]
  have he':(A∩C)∩(B∩C)=A∩B∩C:=by ext n; simp
  rw [he']
#print axioms croot_triple_union_grid_iff
end
end Erdos287
