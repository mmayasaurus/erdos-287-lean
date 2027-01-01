import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical

/-- Restore all bits on a prime-power row to the original gap-safe
pattern. It is enough that the two patterns agree on neighbors of
row sites. This avoids assuming that the row is an isolated interval. -/
theorem xing_restore_row_geometry (A B:Finset ℕ) (a M q:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hcontact:∀ i : ℕ, a ≤ i → i < M →
      (q∣i∧¬q∣(i+1)→(i+1∈A↔i+1∈B))∧
      (¬q∣i∧q∣(i+1)→(i∈A↔i∈B))):
    gapSafe ((B.filter fun n=>¬q∣n)∪(A.filter fun n=>q∣n)) a M := by
  let C:=(B.filter fun n=>¬q∣n)∪(A.filter fun n=>q∣n)
  have hmem (n:ℕ):n∈C↔(¬q∣n∧n∈B)∨(q∣n∧n∈A):=by
    simp [C,and_comm]
  refine ⟨?_,?_,?_⟩
  · rw [hmem]
    by_cases h:q∣a
    · exact Or.inr ⟨h,hA.1⟩
    · exact Or.inl ⟨h,hB.1⟩
  · rw [hmem]
    by_cases h:q∣M
    · exact Or.inr ⟨h,hA.2.1⟩
    · exact Or.inl ⟨h,hB.2.1⟩
  · intro i hi hm
    rw [hmem,hmem]
    by_cases h:q∣i <;> by_cases h':q∣i+1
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
#print axioms xing_restore_row_geometry
end Erdos287
