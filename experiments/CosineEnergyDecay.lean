import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- The Gaussian bound needed for the reciprocal-row Fourier
    argument, derived from the elementary cosine inequality and
    1+x≤exp x. -/
theorem centered_cosine_decay (x:ℝ) (hx:|x|≤1/2) :
    |Real.cos (Real.pi*x)|≤Real.exp (-2*x^2) := by
  have hp : 0<Real.pi := Real.pi_pos
  have h1 : |Real.pi*x|≤Real.pi := by
    rw [abs_mul,abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
  have hhalf : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
  have hnon : 0≤Real.cos (Real.pi*x) := by
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by have h:=(abs_le.mp hhalf).1;linarith,(abs_le.mp hhalf).2⟩
  rw [abs_of_nonneg hnon]
  have hc := Real.cos_le_one_sub_mul_cos_sq h1
  have he : 2/Real.pi^2*(Real.pi*x)^2=2*x^2 := by field_simp
  rw [he] at hc
  exact hc.trans (by have h:=Real.add_one_le_exp (-2*x^2); linarith)

/-- Multiplication turns the finite energy into exponential decay. -/
theorem finite_cosine_energy_decay (J:Finset ℕ) (x:ℕ→ℝ)
    (hx:∀ j∈J,|x j|≤1/2) :
    (∏ j∈J,|Real.cos (Real.pi*x j)|)≤Real.exp (-2*∑ j∈J,(x j)^2) := by
  calc
    _≤∏ j∈J,Real.exp (-2*(x j)^2) := Finset.prod_le_prod₀ (fun j _=>abs_nonneg _) (fun j hj=>centered_cosine_decay (x j) (hx j hj))
    _=_ := by rw [←Real.exp_sum,Finset.mul_sum]

#print axioms centered_cosine_decay
#print axioms finite_cosine_energy_decay
end Erdos287
