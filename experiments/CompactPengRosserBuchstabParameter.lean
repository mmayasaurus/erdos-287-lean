/- Ported from Galuisss/erdos-287-lean commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, Erdos287/LinearSieve/BuchstabParameter.lean; Apache-2.0. Original notices retained. -/
/-
Adapted from lixiang90/chen_theorem, commit 11dcca8fc3ab340358503278c46d72aef072a6e7.
Apache-2.0; see LICENSE and NOTICE in this directory.
-/
import CompactPengRosserSieveParameter

open Finset MeasureTheory

namespace Erdos287.LinearSieve

theorem hasDerivAt_sieveParameter_weight (D t : ℝ) (ht : 1 < t)
    (H : ℝ → ℝ) (hH : DifferentiableAt ℝ H (sieveParameter D t)) :
    HasDerivAt (fun t => H (sieveParameter D t))
      (deriv H (sieveParameter D t) * (-Real.log D * logSieveKernel t)) t :=
  hH.hasDerivAt.comp t (hasDerivAt_sieveParameter D t ht)

theorem integrableOn_sieveParameter_weight_deriv (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (H : ℝ → ℝ)
    (hHd : ∀ s ∈ Set.Icc (sieveParameter D z) (sieveParameter D w), DifferentiableAt ℝ H s)
    (hHc : ContinuousOn (deriv H) (Set.Icc (sieveParameter D z) (sieveParameter D w))) :
    IntegrableOn (deriv (fun t => H (sieveParameter D t))) (Set.Icc w z) := by
  have hcomp := hHc.comp (continuousOn_sieveParameter D w z hw)
    (fun t ht => sieveParameter_mem_Icc hD hw ht)
  have hc : ContinuousOn (fun t => deriv H (sieveParameter D t) *
      (-Real.log D * logSieveKernel t)) (Set.Icc w z) :=
    hcomp.mul (continuousOn_const.mul (continuousOn_logSieveKernel w z hw))
  have hi : IntegrableOn (fun t => deriv H (sieveParameter D t) *
      (-Real.log D * logSieveKernel t)) (Set.Icc w z) := hc.integrableOn_Icc
  apply hi.congr_fun _ measurableSet_Icc
  intro t ht
  exact (hasDerivAt_sieveParameter_weight D t (by linarith [ht.1]) H
    (hHd _ (sieveParameter_mem_Icc hD hw ht))).deriv.symm

/-- The conventional monotonicity of `s H(s)` gives exactly the
logarithmic growth condition used in weighted partial summation. -/
theorem sieveParameter_weight_log_growth (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (hwz : w ≤ z) (H : ℝ → ℝ)
    (hH : AntitoneOn (fun s => s * H s)
      (Set.Icc (sieveParameter D z) (sieveParameter D w))) :
    ∀ t ∈ Set.Icc w z, H (sieveParameter D t) * Real.log z ≤
      H (sieveParameter D z) * Real.log t := by
  intro t ht
  have hst := sieveParameter_mem_Icc hD hw ht
  have hsz := sieveParameter_mem_Icc hD hw (show z ∈ Set.Icc w z from ⟨hwz, le_rfl⟩)
  have hs := hH hsz hst hst.1
  have hL : 0 < Real.log D := Real.log_pos hD
  have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hs' : Real.log D * (H (sieveParameter D t) / Real.log t) ≤
      Real.log D * (H (sieveParameter D z) / Real.log z) := by
    simpa only [sieveParameter, div_mul_eq_mul_div, mul_div_assoc] using hs
  exact (div_le_div_iff₀ hlt hlz).mp ((mul_le_mul_iff_right₀ hL).mp hs')

end Erdos287.LinearSieve
