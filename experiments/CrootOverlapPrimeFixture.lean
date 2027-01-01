import CrootGridUnion
namespace Erdos287
open scoped BigOperators
noncomputable section
def overlapTrimA : Finset ℕ := {75,105}
def overlapTrimB : Finset ℕ := {21,105}
def overlapTrimS : Finset ℕ := Finset.Icc 20 106
/-- Genuine multiples of 5 and 7 respectively. Each deletion separately
clears 3 from its reduced reciprocal denominator, and both are safe
geometrically. The common multiple 105 breaks their union's grid. -/
theorem croot_overlap_prime_fixture :
    (∀ n∈overlapTrimA,5∣n) ∧ (∀ n∈overlapTrimB,7∣n) ∧
    (crootMass overlapTrimA).den∣175 ∧
    (crootMass overlapTrimB).den∣175 ∧
    ¬(crootMass (overlapTrimA∪overlapTrimB)).den∣175 ∧
    gapSafe (overlapTrimS\(overlapTrimA∪overlapTrimB)) 20 106:=by
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  apply croot_protected_union_deletion overlapTrimS (overlapTrimA∪overlapTrimB) 20 106
  · refine ⟨by decide,by decide,?_⟩
    intro n hn hm
    exact Or.inl (Finset.mem_Icc.mpr ⟨hn,hm.le⟩)
  · decide
  · decide
  · decide
  · decide
#print axioms croot_overlap_prime_fixture
end
end Erdos287
