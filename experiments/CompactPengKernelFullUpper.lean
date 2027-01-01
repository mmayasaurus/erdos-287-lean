import CompactPengKernelUpperRectIntegralFast
import CompactPengKernelScale
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole

/-- Extend the dimensionless kernel by zero outside the positive
orthant in the translated x=1+y coordinates. -/
noncomputable def fullMarginal (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (x:Fin m→ℝ) : ℝ :=
  ∫ y, (Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ))).indicator
    (fun y=>tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ *
      (∏ i:Fin r,(y i)⁻¹)) y

theorem fullMarginal_eq_upper (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu1:∀ t≥1,u t=0) (x:Fin m→ℝ) :
    fullMarginal m r n u h δ x = upperMarginal m r n u h δ x := by
  classical
  unfold fullMarginal upperMarginal
  rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ))]
  rw [←integral_indicator (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  by_cases hR:y∈Set.univ.pi (fun _:Fin r=>Ioc (1:ℝ) (n+2:ℝ))
  · have hP:y∈Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ)):=fun i hi=>(hR i hi).1
    simp [hR,hP]
  · by_cases hP:y∈Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ))
    · have hE:∃ i:Fin r,(n+2:ℝ)<y i := by
        by_contra! he
        apply hR
        intro i hi
        exact ⟨hP i hi,he i⟩
      obtain ⟨i,hi⟩:=hE
      have hz:=tensor_partition_zero_above u
        (Fin.append (fun i:Fin m=>x i-1) (fun i:Fin r=>y i-1)) h δ hu1 (Fin.natAdd m i) (by
          simp only [Fin.append_right]
          linarith)
      simp [hR,hP,hz]
    · simp [hR,hP]

theorem fullMarginal_zero_outer (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu1:∀ t≥1,u t=0) (x:Fin m→ℝ) (i:Fin m)
    (hx:(n+2:ℝ)<x i) :
    fullMarginal m r n u h δ x=0 := by
  unfold fullMarginal
  have hz (y:Fin r→ℝ) :=
    tensor_partition_zero_above u
      (Fin.append (fun i:Fin m=>x i-1) (fun i:Fin r=>y i-1)) h δ hu1 (Fin.castAdd r i) (by
        simp only [Fin.append_left]
        linarith)
  simp [hz]

theorem full_kernel_upper (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu1:∀ t≥1,u t=0) :
    (∫ x, (Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))).indicator
      (fun x=>(fullMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))) x)≤
        (Real.log (n+2:ℝ))^(2*r)*(1-(n+2:ℝ)⁻¹)^m := by
  classical
  calc
    _ = ∫ x, (upperMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
        ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+2:ℝ))) := by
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
    _ ≤ _ := upper_rectangle_integral_fast m r n u h δ hu h0 h1

#print axioms fullMarginal_eq_upper
#print axioms fullMarginal_zero_outer
#print axioms full_kernel_upper
end Erdos287.CompactPole
