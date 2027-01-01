import CompactPengKernelTensorRetention
import CompactPengKernelDensityProduct
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos287.CompactPole

/-- A bounded measurable partition that is one off the bad event
retains at least 1-eps of the normalized integral. -/
private theorem integral_retention_pow_helper {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (f:Ω→ℝ) (B:Set Ω)
    (hB:MeasurableSet B) (eps:ℝ) (he:0≤eps)
    (hbad:μ B≤ENNReal.ofReal eps)
    (hf:Measurable f) (hn:∀ᵐ ω ∂μ,0≤f ω ∧ f ω≤1)
    (hgood:∀ᵐ ω ∂μ,ω∉B→f ω=1) :
    1-eps≤∫ ω,f ω ∂μ := by
  have hfi : Integrable f μ := by
    apply (memLp_of_bounded (a:=0) (b:=1) hn hf.aestronglyMeasurable 1).integrable
    norm_num
  have hi : Integrable (Bᶜ.indicator (fun _:Ω=>(1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator hB.compl
  have hae : Bᶜ.indicator (fun _:Ω=>(1:ℝ)) ≤ᵐ[μ] f := by
    filter_upwards [hn,hgood] with ω hω hg
    by_cases h:ω∈B
    · simp [h,hω.1]
    · simp [h,hg h]
  have hc := integral_mono_ae hi hfi hae
  have hbr : μ.real B ≤ eps := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal he)
  have hg : μ.real Bᶜ=1-μ.real B := by rw [measureReal_compl hB,probReal_univ]
  rw [integral_indicator_const 1 hB.compl, smul_eq_mul, mul_one,hg] at hc
  linarith

theorem kernel_tensor_prob_retention_pow (r:ℕ) (m n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hn:0<n) (hm:m≤n+1) (hd:0<δ) (hlog:800<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    1-39204/(Real.log (n+1:ℝ))^2 ≤
      ∫ ω, tensorPartition (n:=n) u (fun i=>ω i-1)
          ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ ^ r
        ∂(Measure.pi (fun _:Fin m=>kernelLaw (n+1))) := by
  classical
  let k:ℝ := n+1
  have hk:1<k:=by dsimp [k]; exact_mod_cast (show 1<n+1 by omega)
  letI : IsProbabilityMeasure (kernelLaw k) := kernelLaw_probability k hk
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>kernelLaw k)
  let h := (99/100)*δ/(k*Real.log k)
  let B : Set (Fin m→ℝ) := {ω | (995/1000)*δ<h*(∑ i:Fin m,(ω i-1))}
  let f : (Fin m→ℝ)→ℝ := fun ω=>(tensorPartition (n:=n) u (fun i=>ω i-1) h δ)^r
  have hk0:0<k:=by linarith
  have hL:0<Real.log k:=Real.log_pos hk
  have hH:0≤h:=by positivity
  have hm':(m:ℝ)≤k:=by dsimp [k]; exact_mod_cast hm
  have hbad : ν B≤ENNReal.ofReal (39204/(Real.log k)^2) := density_product_tail m k δ hk hd hm'
  have hB : MeasurableSet B := by
    unfold B
    apply measurableSet_lt measurable_const
    fun_prop
  have hf : Measurable f := by
    unfold f
    apply Measurable.pow_const
    unfold tensorPartition
    apply Finset.measurable_sum
    intro j hj
    apply Finset.measurable_prod
    intro i hi
    unfold cutoffCell
    split
    · exact hu.measurable.comp (by fun_prop)
    · exact (hu.measurable.comp (by fun_prop)).sub (hu.measurable.comp (by fun_prop))
  have hae : ∀ᵐ ω ∂ν,∀ i:Fin m,ω i∈Ioc 1 k := by
    apply ae_all_iff.2
    intro i
    have hp : MeasurePreserving (Function.eval i) ν (kernelLaw k) :=
      measurePreserving_eval (fun _:Fin m=>kernelLaw k) i
    apply (ae_map_iff hp.measurable.aemeasurable measurableSet_Ioc).mp
    rw [hp.map_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hroom : 4*h*k≤(5/1000)*δ := kernel_scale_slack δ (Real.log k) k h hd hlog hk0 rfl
  change 1-39204/(Real.log k)^2 ≤ ∫ ω,f ω ∂ν
  apply integral_retention_pow_helper ν f B (hB) _ (by positivity) hbad hf
  · apply Filter.Eventually.of_forall
    intro ω
    have hB := tensor_partition_bounds u (fun i=>ω i-1) h δ hu h0 h1 (n:=n)
    exact ⟨pow_nonneg hB.1 _,pow_le_one₀ hB.1 hB.2⟩
  · filter_upwards [hae] with ω hω hgood
    unfold f
    suffices heq:tensorPartition (n:=n) u (fun i=>ω i-1) h δ=1 by rw [heq]; simp
    apply tensor_partition_eq_one u (fun i=>ω i-1) h δ hu0 hu1
    · intro i
      have hx:=hω i
      have hx2:ω i≤k:=hx.2
      dsimp [k] at hx2
      exact ⟨by linarith [hx.1],by linarith⟩
    · exact hH
    · have hb:h*(∑ i:Fin m,(ω i-1))≤(995/1000)*δ := by
        exact le_of_not_gt hgood
      have h2:=mul_le_mul_of_nonneg_left hm' (show 0≤2*h by positivity)
      nlinarith

#print axioms kernel_tensor_prob_retention_pow
#print axioms integral_retention_pow_helper
end Erdos287.CompactPole
