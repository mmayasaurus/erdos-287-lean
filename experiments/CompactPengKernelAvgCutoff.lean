import CompactPengKernelAveraging
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
namespace Erdos287.CompactPole

theorem kernel_avg_range (d:ℝ) (f:ℝ→ℝ) (hd:0<d) (hf:Continuous f)
    (h0:∀ x,0≤f x) (h1:∀ x,f x≤1) :
    (∀ x,0≤kernelAvg d f x) ∧ (∀ x,kernelAvg d f x≤1) := by
  constructor
  · intro x
    unfold kernelAvg
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith) h0) hd.le
  · intro x
    unfold kernelAvg
    apply (div_le_iff₀ hd).2
    have hM := intervalIntegral.integral_mono_on (μ:=volume) (a:=x-d) (b:=x)
      (by linarith) (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun t _=>h1 t)
    simpa using hM

theorem kernel_avg_antitone (d:ℝ) (f:ℝ→ℝ) (hd:0<d) (hf:Continuous f)
    (ha:Antitone f) : Antitone (kernelAvg d f) := by
  intro x y hxy
  unfold kernelAvg
  apply div_le_div_of_nonneg_right _ hd.le
  have hX : (∫ t in (0:ℝ)..d,f (t+x-d))=∫ t in x-d..x,f t := by
    simp_rw [show ∀ t:ℝ,t+x-d=t+(x-d) by intro;ring]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have hY : (∫ t in (0:ℝ)..d,f (t+y-d))=∫ t in y-d..y,f t := by
    simp_rw [show ∀ t:ℝ,t+y-d=t+(y-d) by intro;ring]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [←hX,←hY]
  have hc (z:ℝ):Continuous (fun t:ℝ=>f (t+z-d)) := hf.comp ((continuous_id.add continuous_const).sub continuous_const)
  apply intervalIntegral.integral_mono_on hd.le ((hc y).intervalIntegrable _ _) ((hc x).intervalIntegrable _ _)
  intro t _
  apply ha
  linarith

theorem kernel_avg_endpoints (d w:ℝ) (f:ℝ→ℝ) (hd:0<d) (hf:Continuous f)
    (hL:∀ t≤0,f t=1) (hU:∀ t≥w,f t=0) :
    (∀ t≤0,kernelAvg d f t=1) ∧ (∀ t≥w+d,kernelAvg d f t=0) := by
  constructor
  · intro t ht
    unfold kernelAvg
    have he:(∫ x in t-d..t,f x)=∫ x in t-d..t,(1:ℝ):=by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (show t-d≤t by linarith)] at hx
      exact hL x (hx.2.trans ht)
    rw [he]
    simp [hd.ne']
  · intro t ht
    unfold kernelAvg
    have he:(∫ x in t-d..t,f x)=∫ x in t-d..t,(0:ℝ):=by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (show t-d≤t by linarith)] at hx
      exact hU x (by linarith [hx.1])
    rw [he]
    simp

#print axioms kernel_avg_range
#print axioms kernel_avg_antitone
#print axioms kernel_avg_endpoints
end Erdos287.CompactPole
