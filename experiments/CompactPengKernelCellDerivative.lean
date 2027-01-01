import CompactPengKernelLeibniz
import CompactPengKernelReciprocalDerivative
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole

/-- A shifted cell's numerator derivative bounds transfer to the
actual one-dimensional kernel once the denominator factor is included.
No existence of the smooth cutoff is assumed or claimed beyond hF. -/
theorem kernel_cell_derivative (f:ℝ→ℝ) (t h A R:ℝ) (n:ℕ)
    (hh:0<h) (ht:-h/2<t) (hA:0≤A) (hR:0≤R)
    (hf:ContDiffAt ℝ n f t)
    (hF:∀ i≤n, |iteratedDeriv i f t|≤A*R^i) :
    |iteratedDeriv n (fun t=>f t*(1/(1+t/h))) t|≤
      A*(2*(n !:ℕ))*(R+2/h)^n := by
  have hne:1+t/h≠0:=by
    have hT : -(1/2:ℝ)<t/h := (lt_div_iff₀ hh).2 (by linarith)
    linarith
  have hg : ContDiffAt ℝ n (fun t:ℝ=>1/(1+t/h)) t :=
    contDiffAt_const.div (contDiffAt_const.add (contDiffAt_id.div_const h)) hne
  apply kernel_leibniz_bound f (fun t:ℝ=>1/(1+t/h)) t A (2*(n !:ℕ)) R (2/h) n hA (by positivity) hR (by positivity) hf hg hF
  intro i hi
  refine (kernel_reciprocal_derivative i h t hh ht).trans ?_
  have hfac : (i !:ℝ)≤(n !:ℝ) := by exact_mod_cast Nat.factorial_le hi
  gcongr

#print axioms kernel_cell_derivative
end Erdos287.CompactPole
