import CompactPengJointPoleMass
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
open MeasureTheory
set_option maxHeartbeats 1000000
/-- The scale cancels exactly from the marked pole tensor. -/
theorem compact_normalized_pole_tensor {n:ℕ} {N:ℝ} (hN:1<N)
    (s t:Fin n→ℝ) :
    (Real.log N:ℂ)^n * poleTensor N s t =
     ∏ i, ((1+(s i:ℂ)*Complex.I)*(1+(t i:ℂ)*Complex.I))/(2+((s i:ℂ)+(t i:ℂ))*Complex.I) := by
  have hv:(Real.log N:ℂ)≠0:=by exact_mod_cast (Real.log_pos hN).ne'
  unfold poleTensor
  have hprod : (Real.log N:ℂ)^n = ∏ _i : Fin n, (Real.log N:ℂ) := by simp
  rw [hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold ZetaApprox.coordinatePoleFactor BFMCoefficients.mellinShift
  have hden : (2:ℂ)+((s i:ℂ)+(t i:ℂ))*Complex.I≠0:=by
    intro hh
    have hre:=congrArg Complex.re hh
    simp [Complex.mul_re,Complex.add_re] at hre
  field_simp [hv,hden]
  <;> ring
/-- Absorbing auxiliary unit mass leaves the actual scale-free pole integrand. -/
theorem compact_joint_pole_integral_scale_free {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    {N:ℝ} (hN:1<N) (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hg:(∫ u,g u)=1) :
    (∫ z,compactJointPoleIntegrand e N f A g z) =
     ∫ z : (Fin k→ℝ)×(Fin k→ℝ),compactTensorDensity k f A z.1 * compactTensorDensity k f A z.2 *
      ∏ i, ((1+(z.1 (e (.inr i)):ℂ)*Complex.I)*(1+(z.2 (e (.inr i)):ℂ)*Complex.I))/(2+((z.1 (e (.inr i)):ℂ)+(z.2 (e (.inr i)):ℂ))*Complex.I) := by
  rw [compact_joint_pole_integral_unit_mass e N f A g hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>by
    dsimp only
    rw [show (Real.log N:ℂ)^n*compactTensorDensity k f A z.1*compactTensorDensity k f A z.2*poleTensor N (fun i=>z.1 (e (.inr i))) (fun i=>z.2 (e (.inr i))) =
      (compactTensorDensity k f A z.1*compactTensorDensity k f A z.2)*((Real.log N:ℂ)^n*poleTensor N (fun i=>z.1 (e (.inr i))) (fun i=>z.2 (e (.inr i)))) by ring]
    rw [compact_normalized_pole_tensor hN]
#print axioms compact_normalized_pole_tensor
#print axioms compact_joint_pole_integral_scale_free
end
end Erdos287.CompactPole
