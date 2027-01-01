import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
/-- Restore a whole set of sites simultaneously. Contacts inside the
region are harmless; only changed sites across its boundary matter. -/
theorem xing_restore_region_geometry (A B R:Finset ℕ) (a M:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hcontact:∀ i : ℕ, a ≤ i → i < M →
      (i∈R∧i+1∉R→(i+1∈A↔i+1∈B))∧
      (i∉R∧i+1∈R→(i∈A↔i∈B))):
    gapSafe ((B\R)∪(A∩R)) a M := by
  let C:=(B\R)∪(A∩R)
  have hmem (n:ℕ):n∈C↔(n∉R∧n∈B)∨(n∈R∧n∈A):=by
    simp [C,and_comm]
  refine ⟨?_,?_,?_⟩
  · rw [hmem]
    by_cases h:a∈R
    · exact Or.inr ⟨h,hA.1⟩
    · exact Or.inl ⟨h,hB.1⟩
  · rw [hmem]
    by_cases h:M∈R
    · exact Or.inr ⟨h,hA.2.1⟩
    · exact Or.inl ⟨h,hB.2.1⟩
  · intro i hi hm
    rw [hmem,hmem]
    by_cases h:i∈R <;> by_cases h':i+1∈R
    · have hh:=hA.2.2 i hi hm
      tauto
    · have hh:=hA.2.2 i hi hm
      have hc:=(hcontact i hi hm).1 ⟨h,h'⟩
      tauto
    · have hh:=hA.2.2 i hi hm
      have hc:=(hcontact i hi hm).2 ⟨h,h'⟩
      tauto
    · have hh:=hB.2.2 i hi hm
      tauto
#print axioms xing_restore_region_geometry
end Erdos287
