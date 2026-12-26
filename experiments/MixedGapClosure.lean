import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

/-- A partial move from A to B flips just the chosen elements F
    of the symmetric difference. -/
def mixedMask (A B F : Finset ℕ) : Finset ℕ :=
    (A\((A\B)∩F))∪((B\A)∩F)

def adjacentSites (u v : ℕ) : Prop := u+1=v ∨ v+1=u

/-- Exact mixed-move gap geometry: a removed site can only create
    a forbidden gap with a neighboring not-yet-restored site.
    Both original endpoint masks must be gap-safe. -/
theorem mixed_gap_iff (A B F : Finset ℕ) (a b : ℕ)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b) :
    gapSafe (mixedMask A B F) a b ↔
      ∀ t : ℕ, t ∈ A\B → ∀ r : ℕ, r ∈ B\A → adjacentSites t r → t ∈ F → r ∈ F := by
  classical
  have hmem (n : ℕ) : n∈mixedMask A B F ↔
      (n∈A ∧ ¬(n∉B ∧ n∈F)) ∨ (n∈B ∧ n∉A ∧ n∈F) := by
    simp [mixedMask,Finset.mem_sdiff]
    tauto
  constructor
  · intro h t ht r hr had htF
    obtain ⟨htA,htB⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hrB,hrA⟩ := Finset.mem_sdiff.mp hr
    by_contra hrF
    have htno:t∉mixedMask A B F := by rw [hmem]; tauto
    have hrno:r∉mixedMask A B F := by rw [hmem]; tauto
    obtain ⟨hta,htb⟩ := Finset.mem_Icc.mp (hAI htA)
    obtain ⟨hra,hrb⟩ := Finset.mem_Icc.mp (hBI hrB)
    rcases had with he|he
    · have hh := h.2.2 t hta (by omega)
      rw [he] at hh
      exact hh.elim htno hrno
    · have hh := h.2.2 r hra (by omega)
      rw [he] at hh
      exact hh.elim hrno htno
  · intro hclosure
    refine ⟨(hmem a).mpr (Or.inl ⟨hA.1,by simp [hB.1]⟩),
      (hmem b).mpr (Or.inl ⟨hA.2.1,by simp [hB.2.1]⟩),?_⟩
    intro i hi hj
    by_contra! hno
    have h0 : ¬((i∈A ∧ ¬(i∉B ∧ i∈F)) ∨ (i∈B ∧ i∉A ∧ i∈F)) :=
      fun h=>hno.1 ((hmem i).mpr h)
    have h1 : ¬((i+1∈A ∧ ¬(i+1∉B ∧ i+1∈F)) ∨ (i+1∈B ∧ i+1∉A ∧ i+1∈F)) :=
      fun h=>hno.2 ((hmem (i+1)).mpr h)
    have hga := hA.2.2 i hi hj
    have hgb := hB.2.2 i hi hj
    rcases hga with hiA|hjA
    · have hiB:i∉B := by tauto
      have hiF:i∈F := by tauto
      have hjB:i+1∈B := hgb.resolve_left hiB
      have hjNA:i+1∉A := by tauto
      have hjF := hclosure i (Finset.mem_sdiff.mpr ⟨hiA,hiB⟩)
        (i+1) (Finset.mem_sdiff.mpr ⟨hjB,hjNA⟩) (Or.inl rfl) hiF
      exact h1 (Or.inr ⟨hjB,hjNA,hjF⟩)
    · have hjB:i+1∉B := by tauto
      have hjF:i+1∈F := by tauto
      have hiB:i∈B := hgb.resolve_right hjB
      have hiNA:i∉A := by tauto
      have hiF := hclosure (i+1) (Finset.mem_sdiff.mpr ⟨hjA,hjB⟩)
        i (Finset.mem_sdiff.mpr ⟨hiB,hiNA⟩) (Or.inr rfl) hjF
      exact h0 (Or.inr ⟨hiB,hiNA,hiF⟩)

#print axioms mixed_gap_iff
end Erdos287
