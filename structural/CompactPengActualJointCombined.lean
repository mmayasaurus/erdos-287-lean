import CompactPengActualJointHigh
import CompactPengSmallJointEulerJoin
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem compact_actual_joint_integral_error {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (m : ℕ) (hk : 26 ≤ k) (hn : 1 ≤ n) (hnk : n ≤ k)
    (hm : 60*k+60 ≤ m)
    (hU : 100*k^2 ≤ U) (hUn : 100*n^2 ≤ U) (hUlog : 6 ≤ Real.log U) (hD : 0 < D)
    {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N)
    (hylog : 6 ≤ Real.log y) (hyupper : Real.log y ≤ (Real.log N)^(1/3 : ℝ))
    (hsmallZ : 100*(n:ℝ)*(Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmallP : 16*(n:ℝ)*(2*Real.log U+Real.log D)*(Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmall : 10000*(k:ℝ)^2*((U:ℝ)⁻¹ +
      (1+Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ)) + (Real.log N)^(-(1/3:ℝ))) ≤ 1/4)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (h : ∀ i j s, (1+|s|)^m*‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    (hPinv : (preSievedPrimeProduct y (preSieveModulus U D))⁻¹ ≤ (2+Real.log N)^4)
    (hFrozen : ‖frozenPrimeProduct U D‖ ≤ 1)
    (hF : Integrable (compactJointEulerIntegrand e U D y N f A g))
    (hG : Integrable (compactJointPoleIntegrand e N f A g)) :
    ‖(∫ z, compactJointEulerIntegrand e U D y N f A g z) -
       ∫ z, compactJointPoleIntegrand e N f A g z‖ ≤
      10000*(k:ℝ)^2*((U:ℝ)⁻¹ +
        (1+Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ)) + (Real.log N)^(-(1/3:ℝ))) *
        (2:ℝ)^(k^5+2*k^3) +
      ((2:ℝ)^(k^5+2*k^3+12*k+4)+(2:ℝ)^(k^5+2*k^3))*(Real.log N)⁻¹ := by
  let E := 10000*(k:ℝ)^2*((U:ℝ)⁻¹ +
        (1+Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ)) + (Real.log N)^(-(1/3:ℝ)))
  let H := (Real.log N)^(1/3:ℝ)
  let T := compactAugHighFrequency k H
  let W := compactAugPairNorm k 1 f A g
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW := compact_aug_pair_integral k 1 m f A g hk (by omega) hf h hg hb
  have hW0 : ∀ z, 0 ≤ W z := by
    intro z; unfold W compactAugPairNorm compactTensorNorm compactFrequencyWeight compactAuxNorm; positivity
  have hl := compact_joint_low_integrand_error e (by omega : 1≤k) hn hU hUn hUlog hD hN hv
    hylog hyupper hsmallZ hsmallP hsmall f A g
  have he := compact_joint_high_euler_bound e m hnk hk hm f A g hf h hg hb hN (by linarith) hPinv hFrozen
  have hp := compact_joint_high_pole_bound e m hk (by omega) f A g hf h hg hb hN hG
  have hjoin := compact_integrated_error
    (compactJointEulerIntegrand e U D y N f A g) (compactJointPoleIntegrand e N f A g) W T
    hF hG hW.1 (compact_aug_high_measurable _ _) hE hW0 hl hW.2 he hp
  convert hjoin using 1 <;> dsimp [E] <;> ring

#print axioms compact_actual_joint_integral_error
end
end Erdos287.CompactPole
