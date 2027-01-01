import CompactPengKernelDensityLaw
import CompactPengKernelMeasureTail
import Mathlib.Tactic
open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators
namespace Erdos287.CompactPole

/-- Instantiates the tightened probability bound in the precise product
law from the one-variable kernel, with X_i interpreted as y_i+1.
Only the comparisons with the truncated smooth tensor integral remain. -/
theorem density_product_tail (m:ℕ) (k δ:ℝ)
    (hk:1<k) (hd:0<δ) (hm:(m:ℝ)≤k) :
    (Measure.pi (fun _:Fin m=>kernelLaw k))
      {ω | (995/1000)*δ <
        ((99/100)*δ/(k*Real.log k))*∑ i:Fin m,(ω i-1)} ≤
      ENNReal.ofReal (39204/(Real.log k)^2) := by
  letI : IsProbabilityMeasure (kernelLaw k) := kernelLaw_probability k hk
  let μ := kernelLaw k
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>μ)
  let h := (99/100)*δ/(k*Real.log k)
  have hPres (i:Fin m) : MeasurePreserving (Function.eval i) ν μ :=
    measurePreserving_eval (fun _:Fin m=>μ) i
  have hind : iIndepFun (fun (i:Fin m) (ω:Fin m→ℝ)=>ω i-1) ν :=
    iIndepFun_pi (μ:=fun _:Fin m=>μ) (X:=fun (_:Fin m) (x:ℝ)=>x-1) (fun _=>by fun_prop)
  have hk0 : 0<k := by linarith
  have he : 0<Real.log k := Real.log_pos hk
  have hH : 0≤h := by positivity
  apply continuous_kernel_tail ν Finset.univ (fun i ω=>ω i-1) k h δ (Real.log k)
    hk0 hH hd he _ rfl
  · intro i _
    exact (kernelLaw_memLp k hk).comp_measurePreserving (hPres i)
  · intro i _ j _ hij
    exact hind.indepFun hij
  · intro i _
    have hp := hPres i
    have hmem : AEMeasurable (Function.eval i) ν := hp.measurable.aemeasurable
    have h1 := integral_map (μ:=ν) hmem (f:=fun x:ℝ=>x-1)
      (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>x-1) (ν.map (Function.eval i)))
    rw [hp.map_eq] at h1
    exact h1.symm ▸ kernelLaw_first k hk
  · intro i _
    have hp := hPres i
    have hmem : AEMeasurable (Function.eval i) ν := hp.measurable.aemeasurable
    have h1 := integral_map (μ:=ν) hmem (f:=fun x:ℝ=>(x-1)^2)
      (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>(x-1)^2) (ν.map (Function.eval i)))
    rw [hp.map_eq] at h1
    exact h1.symm ▸ kernelLaw_second k hk
  · simpa using hm

#print axioms density_product_tail
end Erdos287.CompactPole
