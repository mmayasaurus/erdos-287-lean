import XingProdNearOne
open scoped BigOperators
namespace Erdos287

/-- Relative approximation is uniform through the whole central band.
This avoids an absolute error larger than a small Gaussian. -/
theorem xing_relative_gaussian_product (S:Finset ℕ) (u x:ℕ→ℝ)
    (hu:∀ n∈S,0≤u n∧u n≤1) (hx:∀ n∈S,|x n|≤1):
    ‖(∏ n∈S,xingCenteredBernoulli (u n) (x n))/(∏ n∈S,(xingGaussian (u n) (x n):ℂ))-1‖≤
      Real.exp (4*∑ n∈S,|x n|^3)-1:=by
  rw [←Finset.prod_div_distrib,Finset.mul_sum]
  exact xing_prod_near_one_exp S _ _ (fun n hn=>⟨by positivity,
    xing_relative_gaussian _ _ (hu n hn).1 (hu n hn).2 (hx n hn)⟩)

theorem xing_relative_gaussian_positive (S:Finset ℕ) (u x:ℕ→ℝ)
    (hu:∀ n∈S,0≤u n∧u n≤1) (hx:∀ n∈S,|x n|≤1)
    (hsmall:4*∑ n∈S,|x n|^3≤Real.log (3/2)):
    (∏ n∈S,xingGaussian (u n) (x n))/2≤
      (∏ n∈S,xingCenteredBernoulli (u n) (x n)).re := by
  let A:=∏ n∈S,xingCenteredBernoulli (u n) (x n)
  let G:ℝ:=∏ n∈S,xingGaussian (u n) (x n)
  have hG:0<G:=Finset.prod_pos (fun n _=>Real.exp_pos _)
  have h:=xing_relative_gaussian_product S u x hu hx
  rw [←Complex.ofReal_prod] at h
  change ‖A/(G:ℂ)-1‖≤_ at h
  have he:Real.exp (4*∑ n∈S,|x n|^3)≤3/2:=by
    exact (Real.exp_le_exp.mpr hsmall).trans_eq (Real.exp_log (by norm_num))
  have hr:|((A/(G:ℂ)).re-1)|≤1/2:=by
    have hh:=Complex.abs_re_le_norm (A/(G:ℂ)-1)
    rw [Complex.sub_re,Complex.one_re] at hh
    exact hh.trans (h.trans (by linarith))
  have hhalf: (1/2:ℝ)≤(A/(G:ℂ)).re:=by have :=(abs_le.mp hr).1;linarith
  rw [Complex.div_ofReal_re] at hhalf
  change G/2≤A.re
  exact (by simpa [mul_comm,div_eq_mul_inv] using (le_div_iff₀ hG).mp hhalf)

#print axioms xing_relative_gaussian_product
#print axioms xing_relative_gaussian_positive
end Erdos287
