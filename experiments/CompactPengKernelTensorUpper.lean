import CompactPengKernelMarginalLower
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole
set_option maxHeartbeats 4000000

/-- The partition is zero if any coordinate lies beyond its last cell.
This is the full-support bound needed for the upper rectangle comparison. -/
theorem tensor_partition_zero_above {m n:ℕ} (u:ℝ→ℝ) (x:Fin m→ℝ)
    (h δ:ℝ) (hu1:∀ t≥1,u t=0) (i:Fin m) (hx:(n:ℝ)+1≤x i) :
    tensorPartition (n:=n) u x h δ=0 := by
  classical
  unfold tensorPartition
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_contra hne
  have hji:(j i:ℕ)≤n:=by omega
  have hji':((j i:ℕ):ℝ)≤n:=by exact_mod_cast hji
  by_cases hz:(j i:ℕ)=0
  · simp [cutoffCell,hz] at hne
    exact hne (hu1 _ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  · unfold cutoffCell at hne
    rw [if_neg hz] at hne
    exact hne (by rw [hu1 _ (by linarith),hu1 _ (by linarith)];ring)

/-- The full larger rectangle comparison uses exactly the same kernel
with one or two inner integrations and dimension k+1 rather than k. -/
noncomputable def upperMarginal (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (x:Fin m→ℝ) : ℝ :=
  ∫ y, tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ *
    (∏ i:Fin r,(y i)⁻¹) ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioc (1:ℝ) (n+2:ℝ)))

theorem upperMarginal_bounds (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (x:Fin m→ℝ) :
    0≤upperMarginal m r n u h δ x ∧ upperMarginal m r n u h δ x≤(Real.log (n+2:ℝ))^r := by
  let k:ℝ := n+2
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
      upperMarginal m r n u h δ x ≤ ∫ y,∏ i:Fin r,(y i)⁻¹ ∂ν := by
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

theorem upperMarginal_measurable (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) : Measurable (upperMarginal m r n u h δ) := by
  unfold upperMarginal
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

theorem upperMarginal_ge_lower (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (x:Fin m→ℝ) :
    marginalRect m r n u h δ x≤upperMarginal m r n u h δ x := by
  let k:ℝ := n+2
  let ν : Measure (Fin r→ℝ) := Measure.pi (fun _:Fin r=>volume.restrict (Ioc 1 k))
  let ν' : Measure (Fin r→ℝ) := Measure.pi (fun _:Fin r=>volume.restrict (Ioc 1 (n+1:ℝ)))
  let F: (Fin r→ℝ)→ℝ := fun y=>tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ*
    (∏ i:Fin r,(y i)⁻¹)
  have hk:1≤k:=by dsimp [k];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hle:ν'≤ν:=by
    unfold ν ν'
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ)),
      ←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ))]
    apply Measure.restrict_mono _ le_rfl
    intro y hy i hi
    have h':=hy i hi
    exact ⟨h'.1,by dsimp [k];linarith [h'.2]⟩
  have hae : ∀ᵐ y ∂ν,∀ i:Fin r,y i∈Ioc 1 k := by
    unfold ν
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ))]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))).mono (fun y hy i=>hy i (mem_univ i))
  have hfm:Measurable F:=by
    unfold F
    apply Measurable.mul
    · change Measurable (fun y:Fin r→ℝ=>tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ)
      unfold tensorPartition
      apply Finset.measurable_sum
      intro j _
      apply Finset.measurable_prod
      intro i _
      have hA:Measurable (fun y:Fin r→ℝ=>Fin.append (fun i=>x i-1) (fun i=>y i-1) i) := by
        refine Fin.addCases ?_ ?_ i
        · intro i;simp
        · intro i;simp;fun_prop
      unfold cutoffCell
      split
      · exact hu.measurable.comp hA
      · exact (hu.measurable.comp (hA.sub_const _)).sub (hu.measurable.comp ((hA.sub_const _).add_const _))
    · change Measurable (fun y:Fin r→ℝ=>∏ i:Fin r,(y i)⁻¹)
      apply Finset.measurable_prod
      intro i _
      fun_prop
  have hFn : ∀ᵐ y ∂ν, F y∈Icc 0 1 := by
    filter_upwards [hae] with y hy
    have hA:=tensor_partition_bounds u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ hu h0 h1 (n:=n)
    have hP:0≤∏ i:Fin r,(y i)⁻¹:=Finset.prod_nonneg (fun i _=>inv_nonneg.mpr (by linarith [(hy i).1]))
    have hP1:∏ i:Fin r,(y i)⁻¹≤1:=by
      calc
        _ ≤ ∏ _i:Fin r,(1:ℝ) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact inv_nonneg.mpr (by linarith [(hy i).1])
          · intro i _
            exact (inv_le_one₀ (by linarith [(hy i).1])).2 (hy i).1.le
        _ = 1 := by simp
    exact ⟨mul_nonneg hA.1 hP,(mul_le_of_le_one_left hP hA.2).trans hP1⟩
  have hFi : Integrable F ν := by
    apply (memLp_of_bounded hFn hfm.aestronglyMeasurable 1).integrable
    norm_num
  exact integral_mono_measure hle (hFn.mono fun _ hx=>hx.1) hFi

#print axioms upperMarginal_measurable
#print axioms upperMarginal_ge_lower
#print axioms tensor_partition_zero_above
#print axioms upperMarginal_bounds
end Erdos287.CompactPole
