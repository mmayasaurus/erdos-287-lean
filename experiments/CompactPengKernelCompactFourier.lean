import CompactPengKernelFourierDecay
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform
namespace Erdos287.CompactPole

theorem kernel_iterated_support (f:ℝ→ℂ) (j:ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem kernel_integral_norm_on_interval (f:ℝ→ℂ) (a b C:ℝ)
    (hab:a≤b) (hf:Continuous f)
    (hs:tsupport f⊆Icc a b) (hC:∀ t∈Icc a b, ‖f t‖≤C) :
    (∫ t, ‖f t‖)≤(b-a)*C := by
  have hc:HasCompactSupport f:=isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi:Integrable f:=hf.integrable_of_hasCompactSupport hc
  have hEq:(fun t=>‖f t‖)=(Icc a b).indicator (fun t=>‖f t‖):=by
    funext t
    by_cases ht:t∈Icc a b
    · simp [ht]
    · have hnot:t∉tsupport f:=fun h=>ht (hs h)
      have hz : f t=0 := image_eq_zero_of_notMem_tsupport hnot
      simp [ht,hz]
  calc
    _ = ∫ t in Icc a b, ‖f t‖ := by conv_lhs => rw [hEq,integral_indicator measurableSet_Icc]
    _ ≤ ∫ t in Icc a b, C := by
      apply setIntegral_mono_on hi.norm.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      exact hC
    _ = _ := by simp [Real.volume_Icc,hab,measureReal_def,ENNReal.toReal_ofReal,sub_nonneg.mpr hab,smul_eq_mul]

theorem kernel_compact_fourier_decay (f:ℝ→ℂ) (n:ℕ) (a b A B u:ℝ)
    (hab:a≤b) (hf:ContDiff ℝ n f) (hs:tsupport f⊆Icc a b)
    (hA:∀ t∈Icc a b, ‖f t‖≤A)
    (hB:∀ t∈Icc a b, ‖iteratedDeriv n f t‖≤B) :
    (1+|u|)^n*‖𝓕 f u‖≤(2:ℝ)^n*((b-a)*A+((2*Real.pi)^n)⁻¹*((b-a)*B)) := by
  apply kernel_fourier_decay f n u ((b-a)*A) ((b-a)*B) hf
  · intro j hj
    have hc : Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
    have hss : tsupport (iteratedDeriv j f) ⊆ Icc a b := (kernel_iterated_support f j).trans hs
    exact hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hss)
  · exact kernel_integral_norm_on_interval f a b A hab hf.continuous hs hA
  · exact kernel_integral_norm_on_interval _ a b B hab (hf.continuous_iteratedDeriv n le_rfl) ((kernel_iterated_support f n).trans hs) hB

#print axioms kernel_iterated_support
#print axioms kernel_integral_norm_on_interval
#print axioms kernel_compact_fourier_decay
end Erdos287.CompactPole
