import XingWeightedCosineDecay
open scoped BigOperators
namespace Erdos287

/-- The Gaussian bound for a weighted set of Bernoulli choices. -/
theorem xing_weighted_product_decay (S:Finset ℕ) (x u:ℕ→ℝ) (d:ℝ)
    (hd:0≤d) (hd1:d≤1)
    (hx:∀ n∈S,|x n|≤1/2)
    (hu:∀ n∈S,d≤u n ∧ u n≤1-d) :
    ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x n:ℂ)*Complex.I))‖
      ≤Real.exp (-8*d^2*∑ n∈S,(x n)^2) := by
  rw [norm_prod]
  calc
    _≤∏ n∈S,Real.exp (-8*d^2*(x n)^2):=by
      apply Finset.prod_le_prod₀ (fun n _=>norm_nonneg _)
      intro n hn
      obtain ⟨hlo,hhi⟩:=hu n hn
      apply (xing_weighted_centered_decay (x n) (u n) (hx n hn) (by linarith) (by linarith)).trans
      apply Real.exp_le_exp.mpr
      have hprod:d*d≤u n*(1-u n):=mul_le_mul hlo (by linarith) hd (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg (x n))]
    _=_:=by rw [←Real.exp_sum,Finset.mul_sum]

#print axioms xing_weighted_product_decay
end Erdos287
