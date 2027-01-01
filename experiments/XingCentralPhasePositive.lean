import XingDyadicCentralBudget
open scoped BigOperators
namespace Erdos287

/-- Every central frequency contributes a nonnegative real part after
centering at the exact target mean. -/
theorem xing_central_phase_positive (h:ℕ) (hh:64≤h) (S:Finset ℕ)
    (hS:∀ n∈S,2^(3*h-1)≤n∧n≤2^(3*h))
    (u:ℕ→ℝ) (hu:∀ n∈S,0≤u n∧u n≤1) (f:ℤ)
    (hf:f.natAbs≤2^(7*h/4)):
    0≤(Complex.exp (-((∑ n∈S,u n*(2*Real.pi*(f:ℝ)/n):ℝ):ℂ)*Complex.I)*
       ∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp (((2*Real.pi*(f:ℝ)/n:ℝ):ℂ)*Complex.I))).re := by
  obtain ⟨hx,hsmall⟩:=xing_dyadic_central_budget h hh S hS f hf
  let x:=fun n:ℕ=>2*Real.pi*(f:ℝ)/n
  have H:=xing_relative_gaussian_positive S u x hu hx hsmall
  rw [xing_centered_phase_product]
  exact (by apply div_nonneg; exact Finset.prod_nonneg (fun n _=>Real.exp_nonneg _); norm_num : 0≤(∏ n∈S,xingGaussian (u n) (x n))/2).trans H

#print axioms xing_central_phase_positive
end Erdos287
