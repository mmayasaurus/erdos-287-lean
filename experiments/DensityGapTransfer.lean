import Mathlib.Tactic
open scoped BigOperators
namespace DensityGapTransfer

/-- Omitting only a small amount of reciprocal mass bounds the
number of omissions; each omitted site's reciprocal is at least 1/M. -/
theorem omitted_count_le (S : Finset ℕ) (M : ℕ)
    (hM : 0<M) (hS : ∀ d∈S,0<d ∧ d≤M) :
    (S.card:ℚ) ≤ (M:ℚ)*(∑ d∈S,(1:ℚ)/d) := by
  have hsum : (∑ d∈S,(1:ℚ)) ≤ ∑ d∈S,(M:ℚ)/d := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hp,hle⟩ := hS d hd
    have hpr : (0:ℚ)<d := by exact_mod_cast hp
    apply (le_div_iff₀ hpr).mpr
    simp only [one_mul]
    exact_mod_cast hle
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,Finset.mul_sum,mul_one_div] using hsum

/-- Each bad gap can be charged to a distinct omitted site. -/
theorem gap_defect_budget {ι : Type*} [DecidableEq ι] (G : Finset ι)
    (O : Finset ℕ) (w : ι→ℕ)
    (hw : ∀ i∈G,w i∈O) (hinj : Set.InjOn w G) :
    G.card≤O.card := by
  rw [←Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  exact hw i hi

#print axioms omitted_count_le
#print axioms gap_defect_budget
end DensityGapTransfer
