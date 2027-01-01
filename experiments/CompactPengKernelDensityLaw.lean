import CompactPengKernelMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval ENNReal ProbabilityTheory
namespace Erdos287.CompactPole
noncomputable def kernelLaw (k:ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 1 k)).withDensity
    (fun x=>ENNReal.ofReal ((1-k⁻¹)⁻¹*x^(-2:ℤ)))

private theorem norm_pos {k:ℝ} (hk:1<k) : 0<1-k⁻¹ := by
  have h : k⁻¹<1 := (inv_lt_one₀ (by linarith : 0<k)).2 hk
  linarith

theorem kernelLaw_probability (k:ℝ) (hk:1<k) : IsProbabilityMeasure (kernelLaw k) := by
  have h0 : (0:ℝ)∉[[1,k]] := by rw [uIcc_of_le hk.le]; simp
  have h2 : IntervalIntegrable (fun x:ℝ=>x^(-2:ℤ)) volume 1 k :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h0)
  have h2' : Integrable (fun x:ℝ=>x^(-2:ℤ)) (volume.restrict (Ioc 1 k)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le).mp h2
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 1 k)]
      (fun x:ℝ=>(1-k⁻¹)⁻¹*x^(-2:ℤ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx0 : 0<x:=by linarith [hx.1]
    exact mul_nonneg (inv_nonneg.mpr (norm_pos hk).le) (by positivity)
  constructor
  unfold kernelLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (h2'.const_mul _) hnon,
    integral_const_mul, ←intervalIntegral.integral_of_le hk.le,
    kernel_density_integral k hk]
  rw [inv_mul_cancel₀ (norm_pos hk).ne']
  simp

theorem kernelLaw_integral (k:ℝ) (hk:1<k) (f:ℝ→ℝ) :
    (∫ x, f x ∂kernelLaw k) =
      (1-k⁻¹)⁻¹*(∫ x in (1:ℝ)..k, f x*x^(-2:ℤ)) := by
  unfold kernelLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) f,
    ←intervalIntegral.integral_of_le hk.le, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0<x:=by
    rw [uIcc_of_le hk.le] at hx
    linarith [hx.1]
  have h : 0≤(1-k⁻¹)⁻¹*x^(-2:ℤ) := mul_nonneg (inv_nonneg.mpr (norm_pos hk).le) (by positivity)
  dsimp
  rw [ENNReal.toReal_ofReal h]
  ring

theorem kernelLaw_first (k:ℝ) (hk:1<k) :
    (∫ x, x-1 ∂kernelLaw k) ≤ Real.log k := by
  rw [kernelLaw_integral k hk (fun x=>x-1)]
  convert kernel_normalized_first_moment k hk using 1
  ring

theorem kernelLaw_second (k:ℝ) (hk:1<k) :
    (∫ x, (x-1)^2 ∂kernelLaw k) ≤ k := by
  rw [kernelLaw_integral k hk (fun x=>(x-1)^2)]
  convert kernel_normalized_second_moment k hk using 1
  ring

theorem kernelLaw_memLp (k:ℝ) (hk:1<k) :
    MemLp (fun x:ℝ=>x-1) 2 (kernelLaw k) := by
  letI := kernelLaw_probability k hk
  have hae : ∀ᵐ x ∂kernelLaw k,x∈Ioc 1 k :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  apply memLp_of_bounded (a:=0) (b:=k) _ (by fun_prop) 2
  filter_upwards [hae] with x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

#print axioms kernelLaw_probability
#print axioms kernelLaw_integral
#print axioms kernelLaw_first
#print axioms kernelLaw_second
#print axioms kernelLaw_memLp
end Erdos287.CompactPole
