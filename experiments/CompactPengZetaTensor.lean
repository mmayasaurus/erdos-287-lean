import CompactPengFrozenPrimes
import CompactPengZetaModel
import Mathlib.Tactic

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients EulerFactors

private theorem product_near_one {k : ℕ} (f : Fin k → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ i, ‖f i - 1‖ ≤ ε) (hsmall : (k : ℝ) * ε ≤ 1) :
    ‖(∏ i, f i) - 1‖ ≤ 2 * (k : ℝ) * ε := by
  have hs : (∑ i, ‖f i - 1‖) ≤ (k : ℝ) * ε := by
    exact (Finset.sum_le_sum (fun i _ ↦ hf i)).trans_eq (by simp)
  have h := Finset.norm_prod_one_add_sub_one_le Finset.univ (fun i ↦ f i - 1)
  simp only [add_sub_cancel] at h
  apply h.trans
  apply (sub_le_sub_right (Real.exp_le_exp.mpr hs) 1).trans
  have hkε : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have he := Real.abs_exp_sub_one_le (x := (k : ℝ) * ε) (by simpa only [abs_of_nonneg hkε] using hsmall)
  calc
    _ ≤ |Real.exp ((k : ℝ) * ε) - 1| := le_abs_self _
    _ ≤ _ := by simpa only [abs_of_nonneg hkε, mul_assoc] using he

def poleTensor {k : ℕ} (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  ∏ i, ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (s' i))

theorem poleTensor_ne_zero {k : ℕ} {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    poleTensor N s s' ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hz := EulerFactors.mellinShift_re_pos hN (s i)
  have hw := EulerFactors.mellinShift_re_pos hN (s' i)
  exact div_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hz) (Complex.ne_zero_of_re_pos hw))
    (Complex.ne_zero_of_re_pos (by simpa only [Complex.add_re] using add_pos hz hw))

def zetaTensor {k : ℕ} (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  ∏ i, ZetaApprox.coordinateZetaFactor (mellinShift N (s i)) (mellinShift N (s' i))

theorem low_frequency_zetaTensor_error {k : ℕ} {N : ℝ} (hN : 1 < N)
    (hv : 4096 ≤ Real.log N) (s s' : Fin k → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hsmall : 100 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1) :
    ‖zetaTensor N s s' / poleTensor N s s' - 1‖ ≤
      200 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) := by
  unfold zetaTensor poleTensor
  rw [← Finset.prod_div_distrib]
  have h := product_near_one
    (fun i ↦ ZetaApprox.coordinateZetaFactor (mellinShift N (s i)) (mellinShift N (s' i)) /
      ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (s' i)))
    (by positivity : 0 ≤ 100 * (Real.log N) ^ (-(2 / 3 : ℝ)))
    (fun i ↦ low_frequency_zeta_model_error hN hv (hs i) (hs' i))
    (by nlinarith : (k : ℝ) * (100 * (Real.log N) ^ (-(2 / 3 : ℝ))) ≤ 1)
  convert h using 1
  ring

def frozenPoleModel {k : ℕ} (U D : ℕ) (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  poleTensor N s s' / frozenPrimeProduct U D ^ k

theorem frozenPoleModel_ne_zero {k : ℕ} (U D : ℕ) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    frozenPoleModel U D N s s' ≠ 0 :=
  div_ne_zero (poleTensor_ne_zero hN s s') (pow_ne_zero _ (frozenPrimeProduct_ne_zero U D))


end
end Erdos287.ZeroMomentMellin
#print axioms Erdos287.ZeroMomentMellin.low_frequency_zetaTensor_error
