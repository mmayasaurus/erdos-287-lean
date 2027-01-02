import CompactPengMertensSource
import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)

theorem exponent_error {x : ℝ} (hx : 2 ≤ x) :
    |Erdos287.MertensProof.Mertens.E₃ x| ≤ 20 / log x := by
  have htwo : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hfour : log 4 ≤ 3 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hE : Erdos287.MertensProof.Mertens.E₁ ≤ 2 := by
    linarith [Erdos287.MertensProof.Mertens.E₁.le]
  exact (Erdos287.MertensProof.Mertens.E₃.abs_le_explicit hx).trans
    (div_le_div_of_nonneg_right (by linarith) (log_nonneg (by linarith)))

theorem primeProduct_eq {x : ℝ} (hx : 1 < x) :
    primeProduct x = exp (-eulerMascheroniConstant) *
      exp (Erdos287.MertensProof.Mertens.E₃ x) / log x :=
  Erdos287.MertensProof.Mertens.prod_one_minus_div_prime_eq hx

theorem primeProduct_pos {x : ℝ} (hx : 1 < x) : 0 < primeProduct x := by
  rw [primeProduct_eq hx]
  exact div_pos (mul_pos (exp_pos _) (exp_pos _)) (log_pos hx)

theorem normalized_primeProduct_error {x : ℝ} (hx : 2 ≤ x) (hlog : 20 ≤ log x) :
    |exp eulerMascheroniConstant * log x * primeProduct x - 1| ≤ 40 / log x := by
  have hx1 : 1 < x := by linarith
  have hl : 0 < log x := log_pos hx1
  have hsmall : |Erdos287.MertensProof.Mertens.E₃ x| ≤ 1 :=
    (exponent_error hx).trans ((div_le_one hl).mpr hlog)
  have hcancel : exp eulerMascheroniConstant * log x * primeProduct x =
      exp (Erdos287.MertensProof.Mertens.E₃ x) := by
    rw [primeProduct_eq hx1, exp_neg]
    field_simp
  rw [hcancel]
  exact (abs_exp_sub_one_le hsmall).trans (by
    convert mul_le_mul_of_nonneg_left (exponent_error hx) (by norm_num : (0 : ℝ) ≤ 2)
      using 1 <;> ring)

def preSievedPrimeProduct (u W : ℕ) : ℝ :=
  ∏ p ∈ ((Ioc 0 u).filter Nat.Prime) \ W.primeFactors, (1 - (1 : ℝ) / p)

theorem preSievedPrimeProduct_pos (y W : ℕ) : 0 < preSievedPrimeProduct y W := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))

theorem primeProduct_le_preSieved (y W : ℕ) : primeProduct y ≤ preSievedPrimeProduct y W := by
  unfold primeProduct preSievedPrimeProduct
  simp only [Nat.floor_natCast]
  apply Finset.prod_le_prod_of_subset_of_le_one₀ Finset.sdiff_subset
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
  · intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have ht : 0 ≤ (1 : ℝ) / p := by positivity
    linarith

theorem preSievedPrimeProduct_inv_le {y W : ℕ} (hy : 2 ≤ y) (hlog : 80 ≤ log (y : ℝ)) :
    (preSievedPrimeProduct y W)⁻¹ ≤ 6 * log (y : ℝ) := by
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hP := primeProduct_pos (show (1 : ℝ) < y by linarith)
  have hM := (abs_le.mp (normalized_primeProduct_error hyR (by linarith))).1
  have hfrac : 40 / log (y : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by linarith : 0 < log (y : ℝ))).mpr (by linarith)
  have he : exp eulerMascheroniConstant ≤ 3 :=
    ((exp_le_exp.mpr (eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))).trans exp_one_lt_three.le)
  have hm := mul_le_mul_of_nonneg_right he (mul_nonneg (by linarith : 0 ≤ log (y : ℝ)) hP.le)
  have hpinv : (primeProduct y)⁻¹ ≤ 6 * log (y : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ hP).mpr
    nlinarith
  exact ((inv_le_inv₀ (preSievedPrimeProduct_pos y W) hP).mpr (primeProduct_le_preSieved y W)).trans hpinv


theorem compact_frozen_product_norm (P:Finset ℕ) (hp:∀ p∈P,p.Prime) :
    ‖(∏ p∈P,((1:ℂ)-1/(p:ℂ)))‖≤1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _=>norm_nonneg _)
  intro p h
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (hp p h).two_le
  have hi:(1:ℝ)/p≤1:=(div_le_one (by linarith : (0:ℝ)<p)).mpr (by linarith)
  have heq:(1:ℂ)-1/p=((1-1/(p:ℝ):ℝ):ℂ):=by push_cast; rfl
  rw [heq,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have :0≤(1:ℝ)/p:=by positivity
  linarith

theorem compact_small_prime_normalization {y W:ℕ} {v:ℝ}
    (hy:2≤y) (hylog:80≤Real.log (y:ℝ)) (hv:1≤v)
    (hupper:Real.log (y:ℝ)≤v^(1/3:ℝ)) :
    0<preSievedPrimeProduct y W ∧ (preSievedPrimeProduct y W)⁻¹≤(2+v)^4 := by
  refine ⟨preSievedPrimeProduct_pos _ _,?_⟩
  apply (preSievedPrimeProduct_inv_le hy hylog).trans
  have hH : v^(1/3:ℝ) ≤ v :=
    (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hlinear:6*v≤(2+v)^2:=by nlinarith [sq_nonneg (v-1)]
  exact (mul_le_mul_of_nonneg_left (hupper.trans hH) (by norm_num : (0:ℝ)≤6)).trans
    (hlinear.trans (pow_le_pow_right₀ (by linarith : 1≤2+v) (by decide : 2≤4)))

#print axioms preSievedPrimeProduct_inv_le
#print axioms compact_frozen_product_norm
#print axioms compact_small_prime_normalization
end
end Erdos287.CompactPole
