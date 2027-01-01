import XingCenteredPhaseProduct
open scoped BigOperators
namespace Erdos287

/-- A real lower bound on the exact centered Fourier integrand.
This is a pointwise major-arc estimate, not yet a summed major arc. -/
theorem xing_gaussian_real_lower (S:Finset ℕ) (u x:ℕ→ℝ)
    (hu:∀ n∈S,0≤u n ∧ u n≤1) (hx:∀ n∈S,|x n|≤1):
    Real.exp (-(∑ n∈S,u n*(1-u n)*(x n)^2)/2)-
      2*∑ n∈S,|x n|^3 ≤
    (Complex.exp (-((∑ n∈S,u n*x n:ℝ):ℂ)*Complex.I)*
        (∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp ((x n:ℂ)*Complex.I)))).re := by
  rw [xing_centered_phase_product]
  have h:=xing_gaussian_product S u x hu hx
  have hr:=Complex.abs_re_le_norm ((∏ n∈S,xingCenteredBernoulli (u n) (x n))-
      (Real.exp (-(∑ n∈S,u n*(1-u n)*(x n)^2)/2):ℂ))
  have he:=hr.trans h
  rw [Complex.sub_re,Complex.ofReal_re] at he
  have hl: -(2*∑ n∈S,|x n|^3)≤
      (∏ n∈S,xingCenteredBernoulli (u n) (x n)).re-
        Real.exp (-(∑ n∈S,u n*(1-u n)*(x n)^2)/2):=(abs_le.mp he).1
  linarith

#print axioms xing_gaussian_real_lower
end Erdos287
