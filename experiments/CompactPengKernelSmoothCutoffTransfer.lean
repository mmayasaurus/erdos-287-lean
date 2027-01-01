import CompactPengKernelCellDerivative
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole

/-- Derivatives of the left or right shifted cutoff inherit the
uniform bounds by the chain and translation identities. -/
theorem kernel_shift_cutoff_bound (u:ℝ→ℝ) (c b R:ℝ) (n:ℕ)
    (hu:ContDiff ℝ n u) (hR:0≤R)
    (hU:∀ j≤n, ∀ x:ℝ, |iteratedDeriv j u x|≤R^j) :
    ∀ j≤n, ∀ x:ℝ, |iteratedDeriv j (fun x=>u (c*x+b)) x|≤(|c| *R)^j := by
  intro j hj x
  have huj:ContDiff ℝ j u := hu.of_le (by exact_mod_cast hj)
  have he:iteratedDeriv j (fun x=>u (c*x+b)) x=
      c^j*iteratedDeriv j u (c*x+b) := by
    have hf:ContDiff ℝ j (fun z:ℝ=>u (z+b)) :=
      huj.comp (contDiff_id.add contDiff_const)
    rw [iteratedDeriv_comp_const_mul hf c]
    rw [iteratedDeriv_comp_add_const]
  rw [he,abs_mul,abs_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (hU j hj _) (pow_nonneg (abs_nonneg _) _)

theorem kernel_partition_cutoff_derivative (u:ℝ→ℝ) (h R a b t:ℝ) (n:ℕ)
    (hh:0<h) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ j≤n, ∀ x:ℝ, |iteratedDeriv j u x|≤R^j) :
    |iteratedDeriv n (fun x=>u (x/h+a)-u (x/h+b)) t|≤2*(R/h)^n := by
  have hA:ContDiff ℝ n (fun x:ℝ=>u (x/h+a)) := hu.comp ((contDiff_id.div_const h).add contDiff_const)
  have hB:ContDiff ℝ n (fun x:ℝ=>u (x/h+b)) := hu.comp ((contDiff_id.div_const h).add contDiff_const)
  have ha := kernel_shift_cutoff_bound u h⁻¹ a R n hu hR hU n le_rfl t
  have hb := kernel_shift_cutoff_bound u h⁻¹ b R n hu hR hU n le_rfl t
  have he (a:ℝ): (fun x:ℝ=>u (x/h+a))=(fun x:ℝ=>u (h⁻¹*x+a)):=by
    funext x; congr 1; ring
  rw [iteratedDeriv_fun_sub hA.contDiffAt hB.contDiffAt,he a,he b]
  have hbase:|h⁻¹| *R=R/h:=by rw [abs_of_pos (inv_pos.mpr hh)]; ring
  rw [hbase] at ha hb
  exact (abs_sub _ _).trans (by linarith)

#print axioms kernel_shift_cutoff_bound
#print axioms kernel_partition_cutoff_derivative
end Erdos287.CompactPole
