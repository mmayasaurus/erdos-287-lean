import CompactPengZetaTensor
import CompactPengLowFrequencyJoin
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.BFMCoefficients
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
theorem totientEulerProduct_eq_zetaModel {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    (∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) z z') =
      (∏' p : OutsidePrime (preSieveModulus U D), localCorrection p ((p : ℝ) - 1) z z') *
        restrictedZetaModel (preSieveModulus U D) z z' := by
  have hc := correction_multipliable_of_injective hk hU
    (fun p : OutsidePrime (preSieveModulus U D) ↦ (p : ℕ)) Subtype.val_injective
    preSieveOutsidePrime_large (fun p ↦ (p : ℝ) - 1)
    (fun _ ↦ le_rfl) (fun _ ↦ by linarith) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)
  have hm := outside_primeModel_hasProd (preSieveModulus_pos U D).ne' z z' hz hz'
  have hp := hc.hasProd.mul hm
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦
      localCorrection p ((p : ℝ) - 1) z z' * primeModel p z z') =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p ((p : ℝ) - 1) z z') := by
    funext p
    exact div_mul_cancel₀ _ (primeModel_ne_zero (by exact_mod_cast p.property.1.two_le)
      z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le))
  rw [hfun] at hp
  exact hp.tprod_eq

theorem totientEulerProduct_zetaModel_error {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) z z') /
      restrictedZetaModel (preSieveModulus U D) z z' - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  rw [totientEulerProduct_eq_zetaModel hk hU z z' hz hz',
    mul_div_cancel_right₀ _ (restrictedZetaModel_ne_zero z z' hz hz')]
  exact preSieve_correctionProduct_error hk hU D (fun p ↦ (p : ℝ) - 1)
    (fun _ ↦ le_rfl) (fun _ ↦ by linarith) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)

private theorem norm_of_ratio_error {z : ℂ} {ε : ℝ} (h : ‖z - 1‖ ≤ ε) (hε : ε ≤ 2) : ‖z‖ ≤ 3 := by
  have hn := norm_sub_norm_le z (1 : ℂ)
  rw [norm_one] at hn
  linarith

private theorem triple_product_error {A B C : ℂ} {a b c : ℝ}
    (ha : ‖A - 1‖ ≤ a) (hb : ‖B - 1‖ ≤ b) (hc : ‖C - 1‖ ≤ c)
    (hB : ‖B‖ ≤ 3) (hC : ‖C‖ ≤ 3) : ‖A * B * C - 1‖ ≤ 9 * a + 3 * b + c := by
  have heq : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by ring
  rw [heq]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  rw [norm_mul, norm_mul, norm_mul]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have h1 := mul_le_mul ha hB (norm_nonneg _) ha0
  have h2 := mul_le_mul h1 hC (norm_nonneg _) (by positivity : 0 ≤ a * 3)
  have h3 := mul_le_mul hb hC (norm_nonneg _) hb0
  nlinarith

theorem low_frequency_totientEuler_relative_error {k U D : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (hUlog : 6 ≤ Real.log U) (hD : 0 < D)
    {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N) (s s' : Fin k → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hsmallZ : 100 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1)
    (hsmallP : 16 * (k : ℝ) * (2 * Real.log U + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (s' j))) /
      frozenPoleModel U D N s s' - 1‖ ≤
        1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ +
          (1 + Real.log U + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ))) := by
  let z := fun i ↦ mellinShift N (s i)
  let z' := fun i ↦ mellinShift N (s' i)
  let θ := (Real.log N) ^ (-(2 / 3 : ℝ))
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hz : ∀ i, 0 ≤ (z i).re := fun i ↦ (EulerFactors.mellinShift_re_pos hN (s i)).le
  have hz' : ∀ i, 0 ≤ (z' i).re := fun i ↦ (EulerFactors.mellinShift_re_pos hN (s' i)).le
  have hzδ : ∀ i, ‖z i‖ ≤ 2 * θ := fun i ↦ norm_mellinShift_low_frequency hN (by linarith) (hs i)
  have hzδ' : ∀ i, ‖z' i‖ ≤ 2 * θ := fun i ↦ norm_mellinShift_low_frequency hN (by linarith) (hs' i)
  let C := ∏' p : OutsidePrime (preSieveModulus U D), localCorrection p ((p : ℝ) - 1) z z'
  let Z := zetaTensor N s s' / poleTensor N s s'
  let P := frozenPrimeProduct U D ^ k / preSieveModel U D z z'
  have hC : ‖C - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U :=
    preSieve_correctionProduct_error hk hU D (fun p ↦ (p : ℝ) - 1)
      (fun _ ↦ le_rfl) (fun _ ↦ by linarith) z z' hz hz'
  have hZ : ‖Z - 1‖ ≤ 200 * (k : ℝ) * θ := low_frequency_zetaTensor_error hN hv s s' hs hs' hsmallZ
  have hP : ‖P - 1‖ ≤ 32 * (k : ℝ) * (2 * Real.log U + Real.log D) * θ := by
    have hp := frozen_preSieveModel_ratio_error U D hUlog hD z z' hz hz' hzδ hzδ'
      (by dsimp [θ] at *; nlinarith)
    convert hp using 1
    ring
  have hratio : (∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (s' j))) /
      frozenPoleModel U D N s s' = C * Z * P := by
    rw [totientEulerProduct_eq_zetaModel hk hU _ _
      (fun j ↦ EulerFactors.mellinShift_re_pos hN (s j)) (fun j ↦ EulerFactors.mellinShift_re_pos hN (s' j))]
    change (C * (zetaTensor N s s' / (∏ p ∈ badPrimes (preSieveModulus U D), primeModel p z z'))) /
      (poleTensor N s s' / frozenPrimeProduct U D ^ k) = C * Z * P
    rw [← preSieveModel_eq_badPrimes]
    dsimp [Z, P]
    field_simp [poleTensor_ne_zero hN s s', frozenPrimeProduct_ne_zero U D, preSieveModel_ne_zero U D z z' hz hz']
  rw [hratio]
  have hZnorm : ‖Z‖ ≤ 3 := norm_of_ratio_error hZ (by dsimp [θ] at *; nlinarith)
  have hPnorm : ‖P‖ ≤ 3 := norm_of_ratio_error hP (by dsimp [θ] at *; nlinarith)
  apply (triple_product_error hC hZ hP hZnorm hPnorm).trans
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hlu : 0 ≤ Real.log U := by linarith
  have hld := Real.log_natCast_nonneg D
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hcoeff : 600 * (k : ℝ) + 32 * k * (2 * Real.log U + Real.log D) ≤
      1000 * (k : ℝ) ^ 2 * (1 + Real.log U + Real.log D) := by
    calc
      _ ≤ 1000 * (k : ℝ) * (1 + Real.log U + Real.log D) := by
        nlinarith [mul_nonneg hk0 hlu, mul_nonneg hk0 hld]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by norm_num)) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hcoeff hθ
  have hUinv : 0 ≤ (U : ℝ)⁻¹ := by positivity
  dsimp [θ] at *
  simp only [div_eq_mul_inv]
  nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hUinv]


#print axioms low_frequency_totientEuler_relative_error
end
end Erdos287.CompactPole
