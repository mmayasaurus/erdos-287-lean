import XingCenteredGaussian
import XingProductPerturbation
open scoped BigOperators
namespace Erdos287

/-- A whole centered characteristic product is approximated by a
positive Gaussian with explicit cubic error. -/
theorem xing_gaussian_product (S:Finset ℕ) (u x:ℕ→ℝ)
    (hu:∀ n∈S,0≤u n ∧ u n≤1) (hx:∀ n∈S,|x n|≤1):
    ‖(∏ n∈S,xingCenteredBernoulli (u n) (x n))-
      (Real.exp (-(∑ n∈S,u n*(1-u n)*(x n)^2)/2):ℂ)‖≤
      2*∑ n∈S,|x n|^3 := by
  have h:=xing_product_perturbation S (fun n=>xingCenteredBernoulli (u n) (x n))
    (fun n=>(xingGaussian (u n) (x n):ℂ))
    (fun n hn=>xing_centered_norm_le_one _ _ (hu n hn).1 (hu n hn).2)
    (fun n hn=>xing_gaussian_norm_le_one _ _ (hu n hn).1 (hu n hn).2)
  have he:(∏ n∈S,(xingGaussian (u n) (x n):ℂ))=
      (Real.exp (-(∑ n∈S,u n*(1-u n)*(x n)^2)/2):ℂ):=by
    rw [←Complex.ofReal_prod]
    congr 1
    unfold xingGaussian
    rw [←Real.exp_sum]
    congr 1
    simp_rw [neg_mul,div_eq_mul_inv]
    rw [←Finset.sum_mul,←Finset.sum_neg_distrib]
  rw [he] at h
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  exact xing_centered_gaussian _ _ (hu n hn).1 (hu n hn).2 (hx n hn)

#print axioms xing_gaussian_product
end Erdos287
