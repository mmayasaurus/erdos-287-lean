import CompactPengKernelCutoffConstruction
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Extend the inverse factor safely to the left. The multiplier
vanishes on an open neighbourhood of the pole, so no nonsmoothness
is introduced at t=-h. The resulting cell agrees exactly with the
original on t≥0. -/
noncomputable def kernelSafeCell (u:ℝ→ℝ) (h a b:ℝ) (t:ℝ) : ℝ :=
  u (-4*t/h-1)*(u (t/h+a)-u (t/h+b))*(1/(1+t/h))

theorem kernel_safe_cell_smooth (u:ℝ→ℝ) (h a b:ℝ) (n:ℕ)
    (hh:0<h) (hu:ContDiff ℝ n u) (hU:∀ t≥1,u t=0) :
    ContDiff ℝ n (kernelSafeCell u h a b) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht: t = -h
  · have hN:∀ᶠ x in nhds t, x < -h/2 := gt_mem_nhds (by rw [ht];linarith)
    apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [hN] with x hx
    have hx':1≤-4*x/h-1:=by
      have H:2≤-4*x/h:=(le_div_iff₀ hh).2 (by linarith)
      linarith
    unfold kernelSafeCell; rw [hU _ hx']; simp
  · have hne:1+t/h≠0:=by
      intro hzero
      have he:t/h=(-1):=by linarith
      have he' := (div_eq_iff hh.ne').1 he
      apply ht
      linarith
    unfold kernelSafeCell
    have hA:ContDiff ℝ n (fun x:ℝ=>u (-4*x/h-1)) := hu.comp (by fun_prop)
    have hB:ContDiff ℝ n (fun x:ℝ=>u (x/h+a)) := hu.comp (by fun_prop)
    have hC:ContDiff ℝ n (fun x:ℝ=>u (x/h+b)) := hu.comp (by fun_prop)
    have hD:ContDiffAt ℝ n (fun x:ℝ=>1/(1+x/h)) t :=
      contDiffAt_const.div (contDiffAt_const.add (contDiffAt_id.div_const h)) hne
    exact (hA.contDiffAt.mul (hB.contDiffAt.sub hC.contDiffAt)).mul hD

theorem kernel_safe_cell_agrees (u:ℝ→ℝ) (h a b t:ℝ) (hh:0<h)
    (hL:∀ t≤0,u t=1) (ht:0≤t) :
    kernelSafeCell u h a b t=(u (t/h+a)-u (t/h+b))*(1/(1+t/h)) := by
  have he:-4*t/h-1≤0:=by
    have hT: -4*t/h≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    linarith
  unfold kernelSafeCell; rw [hL _ he,one_mul]

theorem kernel_safe_cell_zero_left (u:ℝ→ℝ) (h a b t:ℝ) (hh:0<h)
    (hU:∀ t≥1,u t=0) (ht:t≤-h/2) :
    kernelSafeCell u h a b t=0 := by
  have he:1≤-4*t/h-1:=by
    have hT:2≤-4*t/h:=(le_div_iff₀ hh).2 (by linarith)
    linarith
  unfold kernelSafeCell; rw [hU _ he]; simp

#print axioms kernel_safe_cell_smooth
#print axioms kernel_safe_cell_agrees
#print axioms kernel_safe_cell_zero_left
end Erdos287.CompactPole
