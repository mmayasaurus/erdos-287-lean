import Mathlib.Probability.Moments.Variance
import CompactPengKernelMeasureTail
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators
namespace Erdos287.CompactPole
/-- The actual product-space bridge. The input is one normalized law with
the indicated moments, replicated in any finite number of coordinates. -/
theorem pi_kernel_tail (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (m:ℕ) (k h δ ell:ℝ)
    (hk:0<k) (hh:0≤h) (hd:0<δ) (he:0<ell)
    (hcard:(m:ℝ)≤k) (hscale:h=(99/100)*δ/(k*ell))
    (hLp:MemLp (id:ℝ→ℝ) 2 μ)
    (hme:∫ x, x ∂μ≤ell)
    (hsq:∫ x, x^2 ∂μ≤k) :
    (Measure.pi (fun _:Fin m=>μ)) {ω | (995/1000)*δ < h*(∑ i:Fin m,ω i)} ≤
      ENNReal.ofReal (39204/ell^2) := by
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>μ)
  have hPres (i:Fin m) : MeasurePreserving (Function.eval i) ν μ :=
    measurePreserving_eval (fun _:Fin m=>μ) i
  have hind : iIndepFun (fun (i:Fin m) (ω:Fin m→ℝ)=>ω i) ν :=
    iIndepFun_pi (μ:=fun _:Fin m=>μ) (X:=fun _=>id) (fun _=>aemeasurable_id)
  apply continuous_kernel_tail ν Finset.univ (fun i ω=>ω i) k h δ ell hk hh hd he _ hscale
  · intro i _
    exact hLp.comp_measurePreserving (hPres i)
  · intro i _ j _ hij
    exact hind.indepFun hij
  · intro i _
    have hp := hPres i
    have hmem : AEMeasurable (Function.eval i) ν := hp.measurable.aemeasurable
    have h1 := integral_map (μ:=ν) hmem (f:=id) (aestronglyMeasurable_id : AEStronglyMeasurable (id:ℝ→ℝ) (ν.map (Function.eval i)))
    rw [hp.map_eq] at h1
    simp only [id_eq,Function.eval] at h1
    exact h1.symm ▸ hme
  · intro i _
    have hp := hPres i
    have hmem : AEMeasurable (Function.eval i) ν := hp.measurable.aemeasurable
    have h1 := integral_map (μ:=ν) hmem (f:=fun x:ℝ=>x^2)
      (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>x^2) (ν.map (Function.eval i)))
    rw [hp.map_eq] at h1
    simpa [←h1] using hsq
  · simpa using hcard
#print axioms pi_kernel_tail
end Erdos287.CompactPole
