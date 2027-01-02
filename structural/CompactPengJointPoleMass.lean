-- Following Peng's auxiliary-density Fubini factorization.
import CompactPengActualJointCombined
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin
set_option maxHeartbeats 1000000

theorem compact_joint_pole_integral_factor {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) :
    (∫ z, compactJointPoleIntegrand e N f A g z) =
    (∫ z : (Fin k→ℝ)×(Fin k→ℝ), (Real.log N:ℂ)^n *
       compactTensorDensity k f A z.1 * compactTensorDensity k f A z.2 *
       poleTensor N (fun r ↦ z.1 (e (.inr r))) (fun r ↦ z.2 (e (.inr r)))) *
       (∫ u, g u)^2 := by
  let F : ((Fin k→ℝ)×(Fin k→ℝ)) → ℂ := fun z ↦ (Real.log N:ℂ)^n *
       compactTensorDensity k f A z.1 * compactTensorDensity k f A z.2 *
       poleTensor N (fun r ↦ z.1 (e (.inr r))) (fun r ↦ z.2 (e (.inr r)))
  let G : ℝ×ℝ → ℂ := fun z ↦ g z.1 * g z.2
  have heq : compactJointPoleIntegrand e N f A g = fun z ↦ F z.1 * G z.2 := by
    funext z; unfold compactJointPoleIntegrand compactAugPairDensity F G; ring
  rw [heq]
  change (∫ z, F z.1 * G z.2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul F G]
  have hG : (∫ z, G z) = (∫ u, g u)^2 := by
    unfold G
    change (∫ z, g z.1 * g z.2 ∂(volume.prod volume)) = _
    rw [integral_prod_mul g g, pow_two]
  rw [hG]
theorem compact_joint_pole_integral_unit_mass {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hg : (∫ u, g u) = 1) :
    (∫ z, compactJointPoleIntegrand e N f A g z) =
    (∫ z : (Fin k→ℝ)×(Fin k→ℝ), (Real.log N:ℂ)^n *
       compactTensorDensity k f A z.1 * compactTensorDensity k f A z.2 *
       poleTensor N (fun r ↦ z.1 (e (.inr r))) (fun r ↦ z.2 (e (.inr r)))) := by
  rw [compact_joint_pole_integral_factor, hg]; simp
#print axioms compact_joint_pole_integral_factor
#print axioms compact_joint_pole_integral_unit_mass
end
end Erdos287.CompactPole
