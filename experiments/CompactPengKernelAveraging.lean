import CompactPengKernelPrimitiveFTC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
namespace Erdos287.CompactPole

/-- A uniform convolution, written as a moving interval average. -/
noncomputable def kernelAvg (d:ℝ) (f:ℝ→ℝ) (t:ℝ) : ℝ :=
  (∫ x in t-d..t, f x)/d

theorem kernel_avg_deriv (d:ℝ) (f:ℝ→ℝ) (hf:Continuous f) :
    deriv (kernelAvg d f) = fun t=>(f t-f (t-d))/d := by
  funext t
  have hP (s:ℝ) : HasDerivAt (fun t=>∫ x in 0..t, f x) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hQ := (hP (t-d)).comp t ((hasDerivAt_id t).sub_const d)
  have hE : (kernelAvg d f) = (fun t=>((∫ x in 0..t, f x)-(∫ x in 0..t-d, f x))/d) := by
    funext t
    unfold kernelAvg
    have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable 0 (t-d)) (hf.intervalIntegrable (t-d) t)
    rw [←h]
    ring
  rw [hE]
  have hD := ((hP t).sub hQ).div_const d
  simpa only [Function.comp_def,id_eq,mul_one,Pi.sub_apply] using hD.deriv

theorem kernel_avg_smooth (d:ℝ) (f:ℝ→ℝ) (n:ℕ) (hf:ContDiff ℝ n f) :
    ContDiff ℝ (n+1:ℕ) (kernelAvg d f) := by
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  refine ⟨?_,by simp,?_⟩
  · intro t
    have hP (s:ℝ) : HasDerivAt (fun t=>∫ x in 0..t, f x) (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 s)
        hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    have hQ := (hP (t-d)).comp t ((hasDerivAt_id t).sub_const d)
    have hE : kernelAvg d f = (fun t=>((∫ x in 0..t, f x)-(∫ x in 0..t-d, f x))/d) := by
      funext t
      unfold kernelAvg
      have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.continuous.intervalIntegrable 0 (t-d)) (hf.continuous.intervalIntegrable (t-d) t)
      rw [←h]
      ring
    rw [hE]
    have hD := ((hP t).sub hQ).div_const d
    simpa only [Function.comp_def,id_eq,mul_one,Pi.sub_apply] using hD.differentiableAt
  · rw [kernel_avg_deriv d f hf.continuous]
    exact (hf.sub (hf.comp (contDiff_id.sub contDiff_const))).div_const d

theorem kernel_avg_iterated_bound (d:ℝ) (f:ℝ→ℝ) (n:ℕ)
    (hd:0<d) (hf:ContDiff ℝ n f)
    (hF:∀ j≤n,∀ t:ℝ, |iteratedDeriv j f t|≤(2/d)^j) :
    ∀ j≤n+1, ∀ t:ℝ, |iteratedDeriv j (kernelAvg d f) t|≤(2/d)^j := by
  intro j hj t
  cases j with
  | zero =>
    have h0:∀ x:ℝ, |f x|≤1:=by intro x; simpa using hF 0 (by omega) x
    have hnorm:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=t-d) (b:=t) (C:=1) (by
      intro x hx
      simpa [Real.norm_eq_abs] using h0 x)
    simp only [iteratedDeriv_zero, kernelAvg, abs_div, abs_of_pos hd,pow_zero]
    apply (div_le_iff₀ hd).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hd.le] using hnorm
  | succ j =>
    rw [iteratedDeriv_succ',kernel_avg_deriv d f hf.continuous]
    have hf' : ContDiff ℝ j f := hf.of_le (by exact_mod_cast (show j≤n by omega))
    have hg' : ContDiff ℝ j (fun t=>f (t-d)) := hf'.comp (contDiff_id.sub contDiff_const)
    rw [show (fun t=>(f t-f (t-d))/d)=(fun t=>d⁻¹*(f t-f (t-d))) by funext; ring]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub hf'.contDiffAt hg'.contDiffAt,iteratedDeriv_comp_sub_const]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
    calc
      _ ≤ d⁻¹*(|iteratedDeriv j f t|+|iteratedDeriv j f (t-d)|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ d⁻¹*((2/d)^j+(2/d)^j) := by gcongr <;> apply hF <;> omega
      _ = _ := by rw [pow_succ]; ring

#print axioms kernel_avg_deriv
#print axioms kernel_avg_smooth
#print axioms kernel_avg_iterated_bound
end Erdos287.CompactPole
