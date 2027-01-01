import CompactPengKernelSafeDerivative
import Mathlib.Tactic
open MeasureTheory
open scoped Interval Nat
namespace Erdos287.CompactPole

noncomputable def kernelExtPrimitive (f u:ℝ→ℝ) (h b t:ℝ) : ℝ :=
  u (-4*t/h-1)*(∫ x in t..b, f x)

theorem kernel_integral_primitive_smooth (f:ℝ→ℝ) (b:ℝ) (n:ℕ)
    (hf:ContDiff ℝ n f) :
    ContDiff ℝ (n+1:ℕ) (fun t=>∫ x in t..b,f x) := by
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  refine ⟨?_,by simp,?_⟩
  · intro t
    exact (intervalIntegral.integral_hasDerivAt_left (hf.continuous.intervalIntegrable t b)
       hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt).differentiableAt
  · rw [kernel_actual_primitive_deriv _ _ hf.continuous]
    exact hf.neg

theorem kernel_ext_primitive_smooth (f u:ℝ→ℝ) (h b:ℝ) (n:ℕ)
    (hf:ContDiff ℝ n f) (hu:ContDiff ℝ n u) :
    ContDiff ℝ n (kernelExtPrimitive f u h b) := by
  have hP:ContDiff ℝ n (fun t=>∫ x in t..b,f x) :=
    (kernel_integral_primitive_smooth f b n hf).of_le (by exact_mod_cast Nat.le_succ n)
  exact (hu.comp (by fun_prop : ContDiff ℝ n (fun t:ℝ=>-4*t/h-1))).mul hP

theorem kernel_ext_primitive_right (f u:ℝ→ℝ) (h b t:ℝ)
    (hh:0<h) (hu:∀ t≤0,u t=1) (ht:0≤t) :
    kernelExtPrimitive f u h b t=∫ x in t..b,f x := by
  have he:-4*t/h-1≤0:=by
    have hT:-4*t/h≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    linarith
  unfold kernelExtPrimitive
  rw [hu _ he,one_mul]

theorem kernel_ext_primitive_support (f u:ℝ→ℝ) (h b:ℝ)
    (hh:0<h) (hu:∀ x≥1,u x=0) (hF:∀ x≥b,f x=0) :
    tsupport (kernelExtPrimitive f u h b)⊆Set.Icc (-h/2) b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra! hn
  have hZ:kernelExtPrimitive f u h b t=0:=by
    by_cases hL:t≤-h/2
    · have he:1≤-4*t/h-1:=by
        have hT:2≤-4*t/h:=(le_div_iff₀ hh).2 (by linarith)
        linarith
      unfold kernelExtPrimitive
      rw [hu _ he,zero_mul]
    · have hR:b<t:=by
        by_contra! hr
        exact hn ⟨by linarith,hr⟩
      have he:(∫ x in t..b,f x)=∫ x in t..b,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_ge hR.le] at hx
        exact hF x hx.1
      simp [kernelExtPrimitive,he]
  exact ht hZ

#print axioms kernel_integral_primitive_smooth
#print axioms kernel_ext_primitive_smooth
#print axioms kernel_ext_primitive_right
#print axioms kernel_ext_primitive_support
end Erdos287.CompactPole
