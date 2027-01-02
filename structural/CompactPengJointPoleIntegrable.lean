import CompactPengActualJointIntegrable
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
theorem compact_mellinShift_continuous (N : ℝ) : Continuous (mellinShift N) := by
  unfold mellinShift
  fun_prop

theorem compact_pole_coordinate_continuous {N : ℝ} (hN : 1 < N) :
    Continuous (fun z : ℝ × ℝ ↦ ZetaApprox.coordinatePoleFactor (mellinShift N z.1) (mellinShift N z.2)) := by
  let F : ℝ × ℝ → ℂ := fun z ↦ mellinShift N z.1
  let G : ℝ × ℝ → ℂ := fun z ↦ mellinShift N z.2
  have hF : Continuous F := (compact_mellinShift_continuous N).comp continuous_fst
  have hG : Continuous G := (compact_mellinShift_continuous N).comp continuous_snd
  have hden : ∀ z, F z + G z ≠ 0 := by
    intro z; apply Complex.ne_zero_of_re_pos
    rw [Complex.add_re]
    exact add_pos (mellinShift_re_pos hN _) (mellinShift_re_pos hN _)
  change Continuous (fun z ↦ F z * G z / (F z + G z))
  exact (hF.mul hG).div (hF.add hG) hden

theorem compact_joint_pole_integrable {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (m : ℕ) (hk : 26 ≤ k) (hm : 3 ≤ m)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (h : ∀ i j s, (1+|s|)^m*‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    {N : ℝ} (hN : 1 < N) : Integrable (compactJointPoleIntegrand e N f A g) := by
  have hW := (compact_aug_pair_integral k 1 m f A g hk (by omega) hf h hg hb).1
  let Q : CompactAugCoord k → ℂ := fun z ↦ poleTensor N (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.1.2 (e (.inr r)))
  have hQ : Continuous Q := by
    unfold Q poleTensor
    apply continuous_finsetProd
    intro i _
    let P : CompactAugCoord k → ℝ × ℝ := fun z ↦ (z.1.1 (e (.inr i)), z.1.2 (e (.inr i)))
    have hPl : Continuous (fun z : CompactAugCoord k ↦ z.1.1 (e (.inr i))) :=
      (continuous_apply _).comp (continuous_fst.comp continuous_fst)
    have hPr : Continuous (fun z : CompactAugCoord k ↦ z.1.2 (e (.inr i))) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_fst)
    have hP : Continuous P := hPl.prodMk hPr
    change Continuous ((fun z : ℝ × ℝ ↦ ZetaApprox.coordinatePoleFactor (mellinShift N z.1) (mellinShift N z.2)) ∘ P)
    exact (compact_pole_coordinate_continuous hN).comp hP
  have hD : Continuous (fun z : CompactAugCoord k ↦ (Real.log N : ℂ)^n * compactAugPairDensity k f A g z * Q z) :=
    (continuous_const.mul (compact_aug_density_continuous k f A g hf hg)).mul hQ
  have heq : compactJointPoleIntegrand e N f A g = fun z : CompactAugCoord k ↦ (Real.log N : ℂ)^n * compactAugPairDensity k f A g z * Q z := rfl
  apply hW.mono' (heq ▸ hD.aestronglyMeasurable)
  exact Eventually.of_forall (compact_pole_density_norm_le e hN f A g)
#print axioms compact_joint_pole_integrable
end
end Erdos287.CompactPole
