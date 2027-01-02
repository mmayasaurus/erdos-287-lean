import CompactPengActualJointIntegrands
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.BFMCoefficients Erdos287.SinglePrimeMoment
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

theorem compact_joint_high_euler_bound {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (m : ℕ) (hn : n ≤ k) (hk : 26 ≤ k) (hm : 60*k+60 ≤ m)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j))
    (h : ∀ i j s, (1+|s|)^m * ‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N)
    (hP : (preSievedPrimeProduct y (preSieveModulus U D))⁻¹ ≤ (2+Real.log N)^4)
    (hF : ‖frozenPrimeProduct U D‖ ≤ 1) :
    (∫ z in compactAugHighFrequency k ((Real.log N)^(1/3:ℝ)),
      ‖compactJointEulerIntegrand e U D y N f A g z‖) ≤
      (2:ℝ)^(k^5+2*k^3+12*k+4)*(Real.log N)⁻¹ := by
  let s : CompactAugCoord k → Fin k → ℝ := fun z ↦ compactExpandedFrequency e z.1.1 z.2.1
  let t : CompactAugCoord k → Fin k → ℝ := fun z ↦ compactExpandedFrequency e z.1.2 z.2.2
  have hs : Continuous s := (compactExpandedFrequency_continuous e).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have ht : Continuous t := (compactExpandedFrequency_continuous e).comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have H := compact_actual_capped_tail_continuous_map (W:=preSieveModulus U D) m hn hk hm f A g hf h hg hb
    N (preSievedPrimeProduct y (preSieveModulus U D)) hN hv (preSievedPrimeProduct_pos _ _) hP
      (frozenPrimeProduct U D) hF y (e (.inl 0)) (e (.inl 1)) s t hs ht
  simpa only [compactJointEulerIntegrand, s,t,markedCappedStateWeight_sum] using H

theorem compact_joint_high_pole_bound {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (m : ℕ) (hk : 26 ≤ k) (hm : 6 ≤ m)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j))
    (h : ∀ i j s, (1+|s|)^m * ‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    {N : ℝ} (hN : 1 < N)
    (hI : Integrable (compactJointPoleIntegrand e N f A g)) :
    (∫ z in compactAugHighFrequency k ((Real.log N)^(1/3:ℝ)),
      ‖compactJointPoleIntegrand e N f A g z‖) ≤
      (2:ℝ)^(k^5+2*k^3)*(Real.log N)⁻¹ := by
  let H := (Real.log N)^(1/3:ℝ)
  have hv : 0 < Real.log N := Real.log_pos hN
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hW := (compact_aug_pair_integral k 1 m f A g hk (by omega) hf h hg hb).1
  have htail := compact_aug_pair_tail k 1 3 m f A g hk (by omega) hf h hg hb H hH
  have hden : Real.log N ≤ (1+H)^3 := by
    have hpow : H^3 = Real.log N := by
      dsimp [H]
      rw [← Real.rpow_mul_natCast hv.le]
      norm_num
    rw [← hpow]
    exact pow_le_pow_left₀ hH (by linarith) _
  calc
    _ ≤ ∫ z in compactAugHighFrequency k H, compactAugPairNorm k 1 f A g z :=
      setIntegral_mono_on hI.norm.integrableOn hW.integrableOn (compact_aug_high_measurable _ _)
        (fun z _ ↦ compact_pole_density_norm_le e hN f A g z)
    _ ≤ (2:ℝ)^(k^5+2*k^3)/(1+H)^3 := htail
    _ ≤ _ := by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) hv hden

#print axioms compact_joint_high_euler_bound
#print axioms compact_joint_high_pole_bound
end
end Erdos287.CompactPole
