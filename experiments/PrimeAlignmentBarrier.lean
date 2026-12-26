import SafeDensity
open scoped BigOperators
/-- Retain all odd integers, plus chosen multiples of four only. -/
def phasePattern (a b : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter fun i=>i%2=1 ∨ (i%4=0 ∧ i∈F)
theorem phase_gap_safe (a b : ℕ) (F : Finset ℕ)
    (ha : a%2=1) (hb : b%2=1) (hab : a≤b) :
    gapSafe (phasePattern a b F) a b := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,Or.inl ha⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,Or.inl hb⟩,?_⟩
  intro i hai hib
  by_cases he : i%2=1
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hai,by omega⟩,Or.inl he⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Or.inl (by omega)⟩)
theorem phase_safe_exact (a b : ℕ) (F : Finset ℕ) (i : ℕ) :
    i∈safeInterior (phasePattern a b F) a b ↔ a < i ∧ i < b ∧ i%4=0 ∧ i∈F := by
  constructor
  · intro hi
    obtain ⟨hiN,hiR⟩ := Finset.mem_filter.mp hi
    obtain ⟨hne,hiU⟩ := Finset.mem_erase.mp hiN
    obtain ⟨hiI,hiS,hiL⟩ := Finset.mem_filter.mp hiU
    obtain ⟨hai,hib⟩ := Finset.mem_Icc.mp hiI
    have hS := (Finset.mem_filter.mp hiS).2
    have hL := (Finset.mem_filter.mp hiL).2
    have hR := (Finset.mem_filter.mp hiR).2
    rcases hS with ho|he
    · exfalso
      rcases hL with hL|hL <;> rcases hR with hR|hR <;> omega
    · exact ⟨by omega,by omega,he.1,he.2⟩
  · rintro ⟨hai,hib,h4,hF⟩
    have hS : i∈phasePattern a b F :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Or.inr ⟨h4,hF⟩⟩
    have hL : i-1∈phasePattern a b F :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Or.inl (by omega)⟩
    have hR : i+1∈phasePattern a b F :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Or.inl (by omega)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hS,hL⟩⟩,hR⟩
#print axioms phase_gap_safe
#print axioms phase_safe_exact
/-- A pattern can concentrate every safe removable site into smooth
numbers, so geometry alone does not force alignment with a large prime. -/
theorem phase_no_large_prime (a b L : ℕ) (F : Finset ℕ)
    (hF : ∀ i∈F,∀ p:ℕ,p.Prime → p∣i → p≤L)
    (p : ℕ) (hp : p.Prime) (hbig : L<p) :
    ∀ i∈safeInterior (phasePattern a b F) a b, ¬p∣i := by
  intro i hi hd
  exact (not_le_of_gt hbig) (hF i ((phase_safe_exact a b F i).mp hi).2.2.2 p hp hd)
#print axioms phase_no_large_prime
