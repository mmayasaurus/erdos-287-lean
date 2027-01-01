import CompactPengKernelFullUpper
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole

theorem full_kernel_equals_upper_integral (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu1:∀ t≥1,u t=0) :
    (∫ x, (Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))).indicator
      (fun x=>(fullMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))) x) =
      ∫ x, (upperMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
        ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+2:ℝ))) := by
  classical
  rw [←Measure.restrict_pi_pi (μ:=fun _:Fin m=>(volume:Measure ℝ)),
    ←integral_indicator (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hR:x∈Set.univ.pi (fun _:Fin m=>Ioc (1:ℝ) (n+2:ℝ))
  · have hP:x∈Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ)):=fun i hi=>(hR i hi).1
    simp [hR,hP,fullMarginal_eq_upper m r n u h δ hu1 x]
  · by_cases hP:x∈Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))
    · have hE:∃ i:Fin m,(n+2:ℝ)<x i := by
        by_contra! he
        apply hR
        intro i hi
        exact ⟨hP i hi,he i⟩
      obtain ⟨i,hi⟩:=hE
      simp [hR,hP,fullMarginal_zero_outer m r n u h δ hu1 x i hi]
    · simp [hR,hP]

theorem full_kernel_lower_bridge (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu1:∀ t≥1,u t=0) :
    (∫ x,(marginalRect m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
      ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+1:ℝ)))) ≤
      ∫ x, (Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))).indicator
        (fun x=>(fullMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))) x := by
  rw [full_kernel_equals_upper_integral m r n u h δ hu1]
  let k:ℝ := n+2
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>volume.restrict (Ioc 1 k))
  let ν' : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>volume.restrict (Ioc 1 (n+1:ℝ)))
  let F: (Fin m→ℝ)→ℝ := fun x=>(upperMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
  let G: (Fin m→ℝ)→ℝ := fun x=>(marginalRect m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
  have hle:ν'≤ν:=by
    unfold ν ν'
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin m=>(volume:Measure ℝ)),
      ←Measure.restrict_pi_pi (μ:=fun _:Fin m=>(volume:Measure ℝ))]
    apply Measure.restrict_mono _ le_rfl
    intro y hy i hi
    have h':=hy i hi
    exact ⟨h'.1,by dsimp [k];linarith [h'.2]⟩
  have hae : ∀ᵐ y ∂ν,∀ i:Fin m,y i∈Ioc 1 k := by
    unfold ν
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin m=>(volume:Measure ℝ))]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))).mono (fun y hy i=>hy i (mem_univ i))
  have hP1 : ∀ᵐ x ∂ν, 0≤∏ i:Fin m,(x i)^(-2:ℤ) ∧ ∏ i:Fin m,(x i)^(-2:ℤ)≤1 := by
    filter_upwards [hae] with x hx
    have hp (i:Fin m):0<x i:=by linarith [(hx i).1]
    have hnon (i:Fin m):0≤(x i)^(-2:ℤ):=by positivity
    constructor
    · exact Finset.prod_nonneg (fun i _=>hnon i)
    · calc
        _ ≤ ∏ i:Fin m,(1:ℝ) := by
          apply Finset.prod_le_prod₀ (fun i _=>hnon i)
          intro i _
          rw [zpow_neg]
          norm_num
          exact inv_le_one₀ (by have : 0<x i:=hp i; positivity) |>.2 (by nlinarith [(hx i).1])
        _ = 1 := by simp
  have hFn : ∀ᵐ x ∂ν, F x∈Icc 0 ((Real.log k)^(2*r)) := by
    filter_upwards [hP1] with x hx
    have hB:=upperMarginal_bounds m r n u h δ hu h0 h1 x
    constructor
    · exact mul_nonneg (sq_nonneg _) hx.1
    · calc
        _ ≤ (upperMarginal m r n u h δ x)^2*1 := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)
        _ ≤ _ := by rw [mul_one,Nat.mul_comm 2 r,pow_mul];exact pow_le_pow_left₀ hB.1 hB.2 _
  have hFm : Measurable F := by
    unfold F
    apply Measurable.mul ((upperMarginal_measurable _ _ _ _ _ _ hu).pow_const _)
    apply Finset.measurable_prod
    intro i _
    fun_prop
  have hFi : Integrable F ν := by
    apply (memLp_of_bounded hFn hFm.aestronglyMeasurable 1).integrable
    norm_num
  have hFnon:0≤ᵐ[ν]F:=hFn.mono fun _ hx=>hx.1
  calc
    _ = ∫ x,G x ∂ν' := rfl
    _ ≤ ∫ x,F x ∂ν' := by
      have hGn:0≤ᵐ[ν'] G := by
        filter_upwards [ae_mono hle hP1] with x hx
        exact mul_nonneg (sq_nonneg _) hx.1
      apply integral_mono_of_nonneg hGn (hFi.mono_measure hle)
      filter_upwards [ae_mono hle hP1] with x hx
      apply mul_le_mul_of_nonneg_right _ hx.1
      exact pow_le_pow_left₀ (marginalRect_bounds _ _ _ _ _ _ hu h0 h1 x).1
          (upperMarginal_ge_lower _ _ _ _ _ _ hu h0 h1 x) _
    _ ≤ ∫ x,F x ∂ν:=integral_mono_measure hle hFnon hFi
    _ = _ := rfl
#print axioms full_kernel_lower_bridge
end Erdos287.CompactPole
