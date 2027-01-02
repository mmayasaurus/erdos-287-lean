import CompactPengJointFrequency
import CompactPengCappedTailMeasurable
import CompactPengIntegratedError
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.BFMCoefficients Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.SinglePrimeMoment
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def compactJointEulerIntegrand {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (U D y : ℕ) (N : ℝ) (f : Fin k → Fin k → ℝ → ℂ)
    (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) (z : CompactAugCoord k) : ℂ :=
  ((preSievedPrimeProduct y (preSieveModulus U D) : ℂ)⁻¹ *
    frozenPrimeProduct U D ^ n * (Real.log N : ℂ)^n) * compactAugPairDensity k f A g z *
  (∏' p : OutsidePrime (preSieveModulus U D), markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p
    (compactExpandedFrequency e z.1.1 z.2.1) (compactExpandedFrequency e z.1.2 z.2.2))

def compactJointPoleIntegrand {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (f : Fin k → Fin k → ℝ → ℂ)
    (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) (z : CompactAugCoord k) : ℂ :=
  (Real.log N : ℂ)^n * compactAugPairDensity k f A g z *
    poleTensor N (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.1.2 (e (.inr r)))

theorem compact_joint_low_integrand_error {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hU : 100 * k^2 ≤ U) (hUn : 100 * n^2 ≤ U) (hUlog : 6 ≤ Real.log U)
    (hD : 0 < D) {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N)
    (hylog : 6 ≤ Real.log y) (hyupper : Real.log y ≤ (Real.log N)^(1/3 : ℝ))
    (hsmallZ : 100 * (n : ℝ) * (Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmallP : 16 * (n : ℝ) * (2 * Real.log U + Real.log D) * (Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmall : 10000 * (k : ℝ)^2 * ((U : ℝ)⁻¹ +
      (1 + Real.log U + Real.log D) * (Real.log N)^(-(2/3 : ℝ)) +
      (Real.log N)^(-(1/3 : ℝ))) ≤ 1/4)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (z : CompactAugCoord k) (hz : z ∉ compactAugHighFrequency k ((Real.log N)^(1/3 : ℝ))) :
    ‖compactJointEulerIntegrand e U D y N f A g z - compactJointPoleIntegrand e N f A g z‖ ≤
    (10000 * (k : ℝ)^2 * ((U : ℝ)⁻¹ +
      (1 + Real.log U + Real.log D) * (Real.log N)^(-(2/3 : ℝ)) +
      (Real.log N)^(-(1/3 : ℝ)))) * compactAugPairNorm k 1 f A g z := by
  let s := compactExpandedFrequency e z.1.1 z.2.1
  let t := compactExpandedFrequency e z.1.2 z.2.2
  let E := 10000 * (k : ℝ)^2 * ((U : ℝ)⁻¹ +
      (1 + Real.log U + Real.log D) * (Real.log N)^(-(2/3 : ℝ)) +
      (Real.log N)^(-(1/3 : ℝ)))
  obtain ⟨hs,ht,hu,hw⟩ := compactAugLow_frequency hz
  have hH : 0 ≤ (Real.log N)^(1/3 : ℝ) := by positivity
  have hrel := smallJoint_lowFrequency_relative_error e hk hn hU hUn hUlog hD hN hv
    hylog hyupper s t (compactExpandedFrequency_low e hH _ _ hs hu)
    (compactExpandedFrequency_low e hH _ _ ht hw) hsmallZ hsmallP hsmall
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hpoint := compact_joint_normalized_difference e hN s t (compactAugPairDensity k f A g z) he hrel
  simp only [s,t,compactExpandedFrequency_retained] at hpoint
  unfold compactJointEulerIntegrand compactJointPoleIntegrand
  apply hpoint.trans
  apply mul_le_mul_of_nonneg_left _ he
  calc
    _ ≤ ‖compactAugPairDensity k f A g z‖ *
      (compactFrequencyWeight k 1 z.1.1 * compactFrequencyWeight k 1 z.1.2) :=
      mul_le_mul_of_nonneg_left (compact_retained_weight e _ _) (norm_nonneg _)
    _ ≤ _ := compact_aug_pair_norm_weight k f A g z

#print axioms compact_joint_low_integrand_error
end
end Erdos287.CompactPole
