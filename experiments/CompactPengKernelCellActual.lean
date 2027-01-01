import CompactPengKernelSmoothCutoffTransfer
import Mathlib.Tactic
namespace Erdos287.CompactPole
open scoped Nat
/-- The actual tensor cell inherits the cutoff derivative bound times
the reciprocal denominator bound. Valid for either cell orientation
and every order covered by the smooth cutoff. -/
theorem kernel_cell_actual_derivative (u:ℝ→ℝ) (h R a b t:ℝ) (n:ℕ)
    (hh:0<h) (ht:-h/2<t) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ j≤n, ∀ x:ℝ, |iteratedDeriv j u x|≤R^j) :
    |iteratedDeriv n (fun x=>(u (x/h+a)-u (x/h+b))*(1/(1+x/h))) t|≤
      4*(n !:ℕ)*((R+2)/h)^n := by
  let f : ℝ→ℝ := fun x=>u (x/h+a)-u (x/h+b)
  have hA:ContDiff ℝ n (fun x:ℝ=>u (x/h+a)) := hu.comp ((contDiff_id.div_const h).add contDiff_const)
  have hB:ContDiff ℝ n (fun x:ℝ=>u (x/h+b)) := hu.comp ((contDiff_id.div_const h).add contDiff_const)
  have hf:ContDiffAt ℝ n f t := (hA.sub hB).contDiffAt
  have hF:∀ i≤n, |iteratedDeriv i f t|≤2*(R/h)^i := by
    intro i hi
    have hu' : ContDiff ℝ i u := hu.of_le (by exact_mod_cast hi)
    exact kernel_partition_cutoff_derivative u h R a b t i hh hR hu' (fun j hj=>hU j (hj.trans hi))
  have he:=kernel_cell_derivative f t h 2 (R/h) n hh ht (by norm_num) (by positivity) hf hF
  change _ ≤ _
  convert he using 1 <;> rw [show (R+2)/h=R/h+2/h by ring] <;> ring

#print axioms kernel_cell_actual_derivative
end Erdos287.CompactPole
