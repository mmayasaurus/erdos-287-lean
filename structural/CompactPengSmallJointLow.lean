-- Adapted from Xuyang Peng, SmallJointLowFrequency (commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
import CompactPengFiniteRestore
import CompactPengActualLowFrequency
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.BFMCoefficients Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.SinglePrimeMoment
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem smallJoint_lowFrequency_relative_error {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hU : 100 * k^2 ≤ U) (hUn : 100 * n^2 ≤ U) (hUlog : 6 ≤ Real.log U)
    (hD : 0 < D) {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N)
    (hylog : 6 ≤ Real.log y) (hyupper : Real.log y ≤ (Real.log N) ^ (1/3 : ℝ))
    (s t : Fin k → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1/3 : ℝ))
    (ht : ∀ i, |t i| ≤ (Real.log N) ^ (1/3 : ℝ))
    (hsmallZ : 100 * (n : ℝ) * (Real.log N) ^ (-(2/3 : ℝ)) ≤ 1)
    (hsmallP : 16 * (n : ℝ) * (2 * Real.log U + Real.log D) * (Real.log N) ^ (-(2/3 : ℝ)) ≤ 1)
    (hsmall : 10000 * (k : ℝ)^2 * ((U : ℝ)⁻¹ +
      (1 + Real.log U + Real.log D) * (Real.log N) ^ (-(2/3 : ℝ)) +
      (Real.log N) ^ (-(1/3 : ℝ))) ≤ 1/4) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D),
        markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) /
      ((preSievedPrimeProduct y (preSieveModulus U D) : ℂ) *
        frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) - 1‖ ≤
      10000 * (k : ℝ)^2 * ((U : ℝ)⁻¹ +
      (1 + Real.log U + Real.log D) * (Real.log N) ^ (-(2/3 : ℝ)) +
      (Real.log N) ^ (-(1/3 : ℝ))) := by
  classical
  let W := preSieveModulus U D
  let v := Real.log N
  let θ := v ^ (-(2 / 3 : ℝ))
  let L := 1 + Real.log U + Real.log D
  let E := (U : ℝ)⁻¹ + L * θ + v ^ (-(1 / 3 : ℝ))
  have hNone := hN
  have hv0 : 0 < v := Real.log_pos hNone
  have hv1 : 1 ≤ v := by dsimp [v]; linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hE0 : 0 ≤ E := by
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg D
    dsimp [E, L]
    positivity
  have hU0 : 0 ≤ (U : ℝ)⁻¹ := by positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hneg : 0 ≤ v ^ (-(1 / 3 : ℝ)) := by positivity
  have hvinv : 0 ≤ v⁻¹ := by positivity
  have hylog0 : 0 ≤ Real.log y := by linarith
  have hθy : θ * Real.log y ≤ v ^ (-(1 / 3 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hyupper hθ
    have heq : θ * v ^ (1 / 3 : ℝ) = v ^ (-(1 / 3 : ℝ)) := by
      dsimp [θ]
      rw [← Real.rpow_add hv0]
      congr 1
      ring
    exact hh.trans_eq heq
  have hz : ‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ ≤ 2 * θ := norm_mellinShift_low_frequency hNone hv1 (hs _)
  have hw : ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖ ≤ 2 * θ := norm_mellinShift_low_frequency hNone hv1 (ht _)
  have hfreeze : 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ + ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤
      64 * v ^ (-(1 / 3 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (show 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ +
      ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) ≤ 64 * θ by linarith) hylog0
    nlinarith
  have ha : 100 * (k : ℝ) ^ 2 / U ≤ 1 / 4 := by
    rw [div_eq_mul_inv]
    apply le_trans _ hsmall
    have hEU : (U : ℝ)⁻¹ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    nlinarith [mul_le_mul_of_nonneg_left hEU (by positivity : 0 ≤ (k : ℝ) ^ 2)]
  have hfsmall : 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ + ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤ 1 := by
    apply hfreeze.trans
    have hEv : v ^ (-(1 / 3 : ℝ)) ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    have hh := mul_le_mul_of_nonneg_left hEv (by norm_num : (0 : ℝ) ≤ 64)
    nlinarith
  have hW : 0 < W := preSieveModulus_pos _ _
  have hpprime : ∀ p ∈ smallPrimeSet W y, p.Prime := fun p hp ↦ ((mem_smallPrimeSet hW).mp hp).1
  have hPlarge : ∀ p ∈ smallPrimeSet W y, U < p := by
    intro p hp
    have hm := (mem_smallPrimeSet hW).mp hp
    exact preSieveOutsidePrime_large ⟨p, hm.1, hm.2.2⟩
  have hrestore := finiteRestore_relative_error e hn hU
    (smallPrimeSet W y) Finset.sdiff_subset hPlarge hylog hNone s t ha hfsmall
  rw [finiteFrozenProduct_smallPrimeSet] at hrestore
  have hfull := low_frequency_totientEuler_relative_error hn hUn hUlog hD hN hv
    (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r))) (fun r ↦ hs _) (fun r ↦ ht _) hsmallZ hsmallP
  have hfull' : ‖(∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
      frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r))) - 1‖ ≤
      1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ + L * θ) := by
    have hnle : n ≤ k := by
      have he := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_fin] at he
      omega
    have hle : (n : ℝ) ≤ k := by exact_mod_cast hnle
    have hprod : (∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) =
      ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
        (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r)))) := by
      apply tprod_congr
      intro p
      exact twoMarkedPrimeFactor_eq_localFactor p.property.1 N e s t
    rw [hprod]
    apply hfull.trans
    change 1000 * (n : ℝ)^2 * ((U : ℝ)⁻¹ + L * θ) ≤ _
    gcongr
  have hfullsmall : 1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ + L * θ) ≤ 1 := by
    have hEfull : (U : ℝ)⁻¹ + L * θ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    have hh := mul_le_mul_of_nonneg_left hEfull (by positivity : 0 ≤ (k : ℝ) ^ 2)
    nlinarith
  have hcap := cappedEulerProduct_restore hW e hNone s t hrestore.1
  change _ ≤ 10000 * (k : ℝ) ^ 2 * E
  change (∏' p : OutsidePrime W, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) = _ at hcap
  rw [hcap]
  have hprod : (((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) *
      (∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
      ((preSievedPrimeProduct y W : ℂ) * frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) =
      (((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
        (preSievedPrimeProduct y W : ℂ)) *
      ((∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
        frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) := by ring
  rw [hprod]
  apply (near_one_product_error hrestore.2 hfull' hfullsmall).trans
  rw [div_eq_mul_inv]
  have hEU : (U : ℝ)⁻¹ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hEv : v ^ (-(1 / 3 : ℝ)) ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hEL : (U : ℝ)⁻¹ + L * θ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hhU := mul_le_mul_of_nonneg_left hEU (by positivity : 0 ≤ (k : ℝ) ^ 2)
  have hhL := mul_le_mul_of_nonneg_left hEL (by positivity : 0 ≤ (k : ℝ) ^ 2)
  have hvk : v ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ 2 * E :=
    hEv.trans (le_mul_of_one_le_left hE0 hk2)
  nlinarith only [hfreeze, hhU, hhL, hvk, hE0, mul_nonneg (sq_nonneg (k : ℝ)) hE0]


end
end Erdos287.CompactPole
#print axioms Erdos287.CompactPole.smallJoint_lowFrequency_relative_error
