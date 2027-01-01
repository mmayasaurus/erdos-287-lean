import CompactPengKernelInnerIntegral
import CompactPengKernelRectangleTransfer
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal ProbabilityTheory
namespace Erdos287.CompactPole
noncomputable def marginalRect (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (x:Fin m→ℝ) : ℝ :=
  ∫ y, tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ *
    (∏ i:Fin r,(y i)⁻¹) ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioc (1:ℝ) (n+1:ℝ)))

/-- Lower contribution for J and L, expressed in the dimensionless
coordinates: explicit rectangular marginal with up to two inner
variables, squared, integrated against the normalized outer law. -/
theorem kernel_marginal_normalized_lower (m r n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hn:0<n) (hr:r≤2) (hm:m+r≤n+1) (hd:0<δ)
    (hlog:800<Real.log (n+1:ℝ))
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0)
    (hF:Measurable (marginalRect m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ))
    (hInt:Integrable (fun x=>(marginalRect m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ x)^2)
      (Measure.pi (fun _:Fin m=>kernelLaw (n+1)))) :
    (1-39204/(Real.log (n+1:ℝ))^2)*(Real.log (n+1:ℝ))^(2*r) ≤
      ∫ x,(marginalRect m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ x)^2
        ∂Measure.pi (fun _:Fin m=>kernelLaw (n+1)) := by
  classical
  let k:ℝ := n+1
  have hk:1<k:=by dsimp [k]; exact_mod_cast (show 1<n+1 by omega)
  letI : IsProbabilityMeasure (kernelLaw k) := kernelLaw_probability k hk
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>kernelLaw k)
  let h := (99/100)*δ/(k*Real.log k)
  let B:Set (Fin m→ℝ) := {ω|(995/1000)*δ<h*(∑ i:Fin m,(ω i-1))}
  let F := marginalRect m r n u h δ
  have hk0:0<k:=by linarith
  have he:0<Real.log k:=Real.log_pos hk
  have hh:0≤h:=by positivity
  have hB:MeasurableSet B:=by unfold B;apply measurableSet_lt measurable_const;fun_prop
  have hbad : ν B≤ENNReal.ofReal (39204/Real.log k^2) :=
    density_product_tail m k δ hk hd (by dsimp [k];exact_mod_cast (show m≤n+1 by omega))
  have hroom : 4*h*k≤(5/1000)*δ:=kernel_scale_slack δ _ k h hd hlog hk0 rfl
  have hae:∀ᵐ x ∂ν,∀ i:Fin m,x i∈Ioc 1 k := by
    apply ae_all_iff.2
    intro i
    have hp:MeasurePreserving (Function.eval i) ν (kernelLaw k):=
      measurePreserving_eval (fun _:Fin m=>kernelLaw k) i
    apply (ae_map_iff hp.measurable.aemeasurable measurableSet_Ioc).mp
    rw [hp.map_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hgood : ∀ᵐ x ∂ν,x∉B→F x=(Real.log k)^r := by
    filter_upwards [hae] with x hx hxB
    apply kernel_inner_integral_exact m r n u (fun i=>x i-1) h δ hr hm hu0 hu1 _ hh _ hroom
    · intro i
      have hxk:x i≤k:=(hx i).2
      dsimp [k] at hxk
      exact ⟨by linarith [(hx i).1],by linarith⟩
    · exact le_of_not_gt hxB
  let c:ℝ := (Real.log k)^(2*r)
  have hc:0<c:=by positivity
  -- Comparison of integrals requires integrability of the square;
  -- it follows from boundedness of the cutoff, proved separately.
  have hmeas : Measurable (fun x=>F x^2) := hF.pow_const _
  have hind : Integrable (Bᶜ.indicator (fun _:(Fin m→ℝ)=>c)) ν :=
    (integrable_const c).indicator hB.compl
  have hmono : Bᶜ.indicator (fun _:(Fin m→ℝ)=>c) ≤ᵐ[ν] fun x=>F x^2 := by
    filter_upwards [hgood] with x hx
    by_cases h:x∈B
    · simp [h,sq_nonneg]
    · have hEq := hx h
      simp only [Set.indicator_of_mem (show x∈Bᶜ from h),hEq,c]
      rw [Nat.mul_comm 2 r,pow_mul]
  have hI := integral_mono_ae hind hInt hmono
  have hbr : ν.real B≤39204/Real.log k^2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [integral_indicator_const c hB.compl,smul_eq_mul,probReal_compl_eq_one_sub hB] at hI
  change (1-39204/(Real.log k)^2)*c≤∫ x,F x^2 ∂ν
  exact (mul_le_mul_of_nonneg_right (by linarith) hc.le).trans hI
theorem marginalRect_measurable (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) : Measurable (marginalRect m r n u h δ) := by
  unfold marginalRect
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply Measurable.mul
  · change Measurable (fun (a:(Fin m→ℝ)×(Fin r→ℝ))=>tensorPartition (n:=n) u (Fin.append (fun i=>a.1 i-1) (fun i=>a.2 i-1)) h δ)
    unfold tensorPartition
    apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_prod
    intro i _
    have hA:Measurable (fun (p:(Fin m→ℝ)×(Fin r→ℝ))=>
      Fin.append (fun i=>p.1 i-1) (fun i=>p.2 i-1) i) := by
      refine Fin.addCases ?_ ?_ i
      · intro i; simp;fun_prop
      · intro i; simp;fun_prop
    unfold cutoffCell
    split
    · exact hu.measurable.comp hA
    · exact (hu.measurable.comp (hA.sub_const _)).sub
        (hu.measurable.comp ((hA.sub_const _).add_const _))
  · change Measurable (fun (a:(Fin m→ℝ)×(Fin r→ℝ))=>∏ i:Fin r,(a.2 i)⁻¹)
    apply Finset.measurable_prod
    intro i _
    fun_prop

theorem marginalRect_bounds (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (x:Fin m→ℝ) :
    0≤marginalRect m r n u h δ x ∧ marginalRect m r n u h δ x≤(Real.log (n+1:ℝ))^r := by
  let k:ℝ := n+1
  let ν : Measure (Fin r→ℝ) := Measure.pi (fun _:Fin r=>volume.restrict (Ioc 1 k))
  have hkn:1≤k:=by dsimp [k];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hae : ∀ᵐ y ∂ν,∀ i:Fin r,y i∈Ioc 1 k := by
    unfold ν
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ))]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))).mono (fun y hy i=>hy i (mem_univ i))
  have hT : ∀ y:Fin r→ℝ,0≤tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ ∧
      tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ≤1 :=
    fun _=>tensor_partition_bounds _ _ _ _ hu h0 h1
  have hn1 : ∀ᵐ y ∂ν,0≤∏ i:Fin r,(y i)⁻¹ := by
    filter_upwards [hae] with y hy
    exact Finset.prod_nonneg (fun i _=>inv_nonneg.mpr (by linarith [(hy i).1]))
  have h0' : 0 ≤ᵐ[ν] fun y=> tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ*(∏ i:Fin r,(y i)⁻¹) :=
    hn1.mono (fun y hy=>mul_nonneg (hT y).1 hy)
  have hi : IntervalIntegrable (fun y:ℝ=>y⁻¹) volume 1 k:=by
    have hzero:(0:ℝ)∉[[1,k]]:=by rw [uIcc_of_le hkn];simp
    simpa using (intervalIntegral.intervalIntegrable_zpow (n:=(-1:ℤ)) (Or.inr hzero) :
      IntervalIntegrable (fun y:ℝ=>y^(-1:ℤ)) volume 1 k)
  have hi' : Integrable (fun y:ℝ=>y⁻¹) (volume.restrict (Ioc 1 k)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hkn).mp hi
  have hprod : Integrable (fun y:Fin r→ℝ=>∏ i:Fin r,(y i)⁻¹) ν :=
    Integrable.fintype_prod (fun _=>hi')
  constructor
  · exact integral_nonneg_of_ae h0'
  · calc
      marginalRect m r n u h δ x ≤ ∫ y,∏ i:Fin r,(y i)⁻¹ ∂ν := by
        apply integral_mono_of_nonneg h0' hprod
        filter_upwards [hn1] with y hy
        exact mul_le_of_le_one_left hy (hT y).2
      _ = (∫ y,y⁻¹ ∂volume.restrict (Ioc 1 k))^r := by
        unfold ν
        rw [integral_fintype_prod_eq_pow]
        simp
      _ = _ := by
        rw [←intervalIntegral.integral_of_le hkn,integral_inv_of_pos (by norm_num) (by linarith)]
        simp [k]

theorem kernel_marginal_lower_actual (m r n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hn:0<n) (hr:r≤2) (hm:m+r≤n+1) (hd:0<δ)
    (hlog:800<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    (1-39204/(Real.log (n+1:ℝ))^2)*(Real.log (n+1:ℝ))^(2*r) *
      (1-(n+1:ℝ)⁻¹)^m ≤
      ∫ x,(marginalRect m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ x)^2 *
          (∏ i:Fin m,(x i)^(-2:ℤ))
        ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+1:ℝ))) := by
  let k:ℝ := n+1
  have hk:1<k:=by dsimp [k]; exact_mod_cast (show 1<n+1 by omega)
  letI : IsProbabilityMeasure (kernelLaw k) := kernelLaw_probability k hk
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>kernelLaw k)
  let h := (99/100)*δ/(k*Real.log k)
  let F := marginalRect m r n u h δ
  have hk0:0<k:=by linarith
  have he:0<Real.log k:=Real.log_pos hk
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk
  have ha:0<1-k⁻¹:=by linarith
  have hF:Measurable F:=marginalRect_measurable _ _ _ _ _ _ hu
  have hInt:Integrable (fun x=>F x^2) ν := by
    apply (memLp_of_bounded (a:=0) (b:=(Real.log k)^(2*r)) _ (hF.pow_const _).aestronglyMeasurable 1).integrable
    · norm_num
    · apply Filter.Eventually.of_forall
      intro x
      have hB:=marginalRect_bounds m r n u h δ hu h0 h1 x
      refine ⟨sq_nonneg _,?_⟩
      rw [Nat.mul_comm 2 r,pow_mul]
      exact pow_le_pow_left₀ hB.1 hB.2 _
  have hR := kernel_marginal_normalized_lower m r n u δ hn hr hm hd hlog hu0 hu1 hF hInt
  rw [kernel_pi_integral_transfer m k hk] at hR
  have hS := mul_le_mul_of_nonneg_right hR (pow_nonneg ha.le m)
  have hcancel : ((1-k⁻¹)⁻¹)^m * (1-k⁻¹)^m=1 := by
    rw [←mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
  rw [mul_comm (((1-k⁻¹)⁻¹)^m) _] at hS
  simp only [mul_assoc, hcancel, mul_one] at hS
  rw [←mul_assoc] at hS
  simpa [k] using hS

#print axioms kernel_marginal_lower_actual
#print axioms marginalRect_measurable
#print axioms marginalRect_bounds
#print axioms kernel_marginal_normalized_lower
end Erdos287.CompactPole
