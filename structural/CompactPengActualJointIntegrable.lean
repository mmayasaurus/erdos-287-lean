import CompactPengActualJointCombined
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem compact_aug_density_continuous (k : ℕ) (f : Fin k → Fin k → ℝ → ℂ)
    (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) (hf : ∀ i j, Continuous (f i j))
    (hg : Continuous g) : Continuous (compactAugPairDensity k f A g) := by
  unfold compactAugPairDensity compactTensorDensity
  have hC : Continuous (fun z : Fin k → ℝ ↦ ∑ a∈A, ∏ i,f i (a i) (z i)) := by
    apply continuous_finsetSum; intro a _
    apply continuous_finsetProd; intro i _
    exact (hf i (a i)).comp (continuous_apply i)
  exact (((hC.comp (continuous_fst.comp continuous_fst)).mul
    (hC.comp (continuous_snd.comp continuous_fst))).mul
    (hg.comp (continuous_fst.comp continuous_snd))).mul
    (hg.comp (continuous_snd.comp continuous_snd))

theorem compact_joint_euler_integrable {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (m : ℕ) (hn : n ≤ k) (hk : 26 ≤ k) (hm : 2 ≤ m)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (h : ∀ i j s, (1+|s|)^m*‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (hPinv : (preSievedPrimeProduct y (preSieveModulus U D))⁻¹ ≤ (2+Real.log N)^4)
    (hFrozen : ‖frozenPrimeProduct U D‖ ≤ 1) :
    Integrable (compactJointEulerIntegrand e U D y N f A g) := by
  let P := preSievedPrimeProduct y (preSieveModulus U D)
  let v := Real.log N
  let F := frozenPrimeProduct U D
  let C := v^k*(1+v)^(12*k)*(2+v)^4
  let s : CompactAugCoord k → Fin k → ℝ := fun z ↦ compactExpandedFrequency e z.1.1 z.2.1
  let t : CompactAugCoord k → Fin k → ℝ := fun z ↦ compactExpandedFrequency e z.1.2 z.2.2
  have hs : Continuous s := (compactExpandedFrequency_continuous e).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have ht : Continuous t := (compactExpandedFrequency_continuous e).comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hMeas := (compact_capped_euler_measurable (W:=preSieveModulus U D) hN y
    (e (.inl 0)) (e (.inl 1))).comp (hs.prodMk ht).measurable
  have hp : ∀ z, ‖compactJointEulerIntegrand e U D y N f A g z‖ ≤ C*compactAugPairNorm k 0 f A g z := by
    intro z
    have hEuler := compact_actual_capped_euler_bound (W:=preSieveModulus U D) hN hv y
      (e (.inl 0)) (e (.inl 1)) (s z) (t z)
    have hpoint := compact_normalized_euler_bound k n hn v P F (compactAugPairDensity k f A g z) _
      hv (preSievedPrimeProduct_pos _ _) hPinv hFrozen hEuler
    rw [compact_aug_density_norm] at hpoint
    simpa only [compactJointEulerIntegrand,s,t,markedCappedStateWeight_sum] using hpoint
  have hbase := (compact_aug_pair_integral k 0 m f A g hk (by omega) hf h hg hb).1
  apply (hbase.const_mul C).mono'
  · let B : CompactAugCoord k → ℂ := fun z ↦ ((P:ℂ)⁻¹ * F^n * (v:ℂ)^n) * compactAugPairDensity k f A g z
    let L : CompactAugCoord k → ℂ := fun z ↦ ∏' p : OutsidePrime (preSieveModulus U D),
      ∑ a : PrimeState k, markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) p a (s z) (t z)
    have hC : Continuous B := continuous_const.mul (compact_aug_density_continuous k f A g hf hg)
    have hA : Measurable L := hMeas
    have hM : AEStronglyMeasurable (fun z ↦ B z * L z) volume :=
      hC.aestronglyMeasurable.mul hA.aestronglyMeasurable
    have heq : compactJointEulerIntegrand e U D y N f A g = fun z ↦ B z * L z := by
      funext z
      unfold compactJointEulerIntegrand B L
      simp only [s,t,markedCappedStateWeight_sum]
      rfl
    rw [heq]
    exact hM
  · exact Eventually.of_forall hp

#print axioms compact_joint_euler_integrable
end
end Erdos287.CompactPole
