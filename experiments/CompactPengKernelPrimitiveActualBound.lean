import CompactPengKernelCutoffPrimitive
import Mathlib.Tactic
open MeasureTheory
open scoped Interval Nat
namespace Erdos287.CompactPole
/-- A complete derivative bound for the regularized primitive on
its support. Pointwise bounds for the integrand and its derivatives
are global; the zeroth-order integral is bounded by the interval length. -/
theorem kernel_ext_primitive_bound (f u:ℝ→ℝ) (h b t A R S:ℝ) (n:ℕ)
    (hh:0<h) (hb:-h/2≤t) (ht:t≤b) (hlen:b-t≤2)
    (hA:0≤A) (hR:1≤R) (hS:0≤S)
    (hf:ContDiff ℝ n f) (hu:ContDiff ℝ n u)
    (hF:∀ j≤n,∀ x:ℝ, |iteratedDeriv j f x|≤A*R^j)
    (hU:∀ j≤n,∀ x:ℝ, |iteratedDeriv j u x|≤S^j) :
    |iteratedDeriv n (kernelExtPrimitive f u h b) t|≤2*A*(4*S/h+R)^n := by
  let P:ℝ→ℝ := fun t=>∫ x in t..b,f x
  have hP:ContDiff ℝ n P :=
    (kernel_integral_primitive_smooth f b n hf).of_le (by exact_mod_cast Nat.le_succ n)
  have h0:∀ x,|f x|≤A:=by intro x;simpa using hF 0 (by omega) x
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=t) (b:=b) (C:=A) (by intro x hx; simpa [Real.norm_eq_abs] using h0 x)
  have hInt':|P t|≤2*A:=by
    dsimp [P]
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] at hInt
    exact hInt.trans (by nlinarith [mul_nonneg hA (show 0≤2-(b-t) by linarith)])
  have hPB:=kernel_primitive_derivative_bound P f t A R (2*A) n (kernel_actual_primitive_deriv f b hf.continuous) hInt' (by linarith) hR (fun j hj=>hF j hj t)
  let c:ℝ→ℝ := fun x=>u (-4*x/h-1)
  have hc:ContDiff ℝ n c:=hu.comp (by fun_prop)
  have hC:∀ j≤n,|iteratedDeriv j c t|≤1*(4*S/h)^j:=by
    intro j hj
    have he:=kernel_shift_cutoff_bound u (-4/h) (-1) S n hu hS hU j hj t
    have heq:c=(fun x=>u ((-4/h)*x+(-1))):=by funext; dsimp [c]; congr 1; ring
    rw [heq]
    have hb':|(-4/h:ℝ)| * S=4*S/h:=by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hh.le)];ring
    rw [hb'] at he
    simpa using he
  have hB:=kernel_leibniz_bound c P t 1 (2*A) (4*S/h) R n (by norm_num) (by positivity) (by positivity) (by linarith) hc.contDiffAt hP.contDiffAt hC hPB
  change |iteratedDeriv n (fun t=>c t*P t) t|≤_
  simpa using hB

#print axioms kernel_ext_primitive_bound
end Erdos287.CompactPole
