import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
/-- The exact boundary condition for restoring a region: only an
inside addition adjacent to an outside removal obstructs restoration. -/
theorem xing_restore_directed_contacts (A B R:Finset ℕ) (a M:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M):
    gapSafe ((B\R)∪(A∩R)) a M ↔
      ∀ i : ℕ, a ≤ i → i < M →
      (i∈R∧i+1∉R→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉R∧i+1∈R→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)) := by
  let C:=(B\R)∪(A∩R)
  have hmem (n:ℕ):n∈C↔(n∉R∧n∈B)∨(n∈R∧n∈A):=by
    simp [C,and_comm]
  constructor
  · intro h i hi hm
    have hh:=h.2.2 i hi hm
    rw [hmem,hmem] at hh
    tauto
  · intro h
    refine ⟨?_,?_,?_⟩
    · rw [hmem]
      by_cases hh:a∈R
      · exact Or.inr ⟨hh,hA.1⟩
      · exact Or.inl ⟨hh,hB.1⟩
    · rw [hmem]
      by_cases hh:M∈R
      · exact Or.inr ⟨hh,hA.2.1⟩
      · exact Or.inl ⟨hh,hB.2.1⟩
    · intro i hi hm
      have h1:=hA.2.2 i hi hm
      have h2:=hB.2.2 i hi hm
      have h3:=h i hi hm
      rw [hmem,hmem]
      tauto
#print axioms xing_restore_directed_contacts
end Erdos287
