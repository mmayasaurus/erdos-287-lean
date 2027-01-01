import XingGaussianProduct
open scoped BigOperators
namespace Erdos287

/-- Removing the exact mean phase turns the original characteristic
product into the centered factors. -/
theorem xing_centered_phase_identity (u x:ℝ):
    Complex.exp (-((u*x:ℝ):ℂ)*Complex.I)*((1-(u:ℂ))+(u:ℂ)*Complex.exp ((x:ℂ)*Complex.I))=
      xingCenteredBernoulli u x := by
  unfold xingCenteredBernoulli
  rw [mul_add]
  have he: -((u*x:ℝ):ℂ)*Complex.I+(x:ℂ)*Complex.I=((((1-u)*x:ℝ):ℂ)*Complex.I):=by push_cast;ring
  rw [←he,Complex.exp_add]
  ring

theorem xing_centered_phase_product (S:Finset ℕ) (u x:ℕ→ℝ):
    Complex.exp (-((∑ n∈S,u n*x n:ℝ):ℂ)*Complex.I)*
        (∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp ((x n:ℂ)*Complex.I)))=
      ∏ n∈S,xingCenteredBernoulli (u n) (x n) := by
  have he:-((∑ n∈S,u n*x n:ℝ):ℂ)*Complex.I=
      ∑ n∈S,-((u n*x n:ℝ):ℂ)*Complex.I:=by
    push_cast
    rw [←Finset.sum_neg_distrib,←Finset.sum_mul]
  rw [he,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro n hn
  exact xing_centered_phase_identity _ _

#print axioms xing_centered_phase_identity
#print axioms xing_centered_phase_product
end Erdos287
