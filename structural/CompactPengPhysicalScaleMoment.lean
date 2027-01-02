import CompactPengPhysicalScale
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 2000000
private theorem scale_positive_iff (m:ℕ) (h:ℝ) (hh:0<h) (x:Fin m→ℝ):
    (fun i=>h⁻¹*x i+1)∈Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ)) ↔ x∈Set.univ.pi (fun _:Fin m=>Ioi (0:ℝ)):=by
  constructor
  · intro H i hi
    have H1:=H i hi
    change 1<h⁻¹*x i+1 at H1
    change 0<x i
    by_contra! hn
    have hnon:h⁻¹*x i≤0:=mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) hn
    linarith
  · intro H i hi
    change 1<h⁻¹*x i+1
    have H1:0<x i:=H i hi
    have hp:=mul_pos (inv_pos.mpr hh) H1
    linarith

private theorem scaled_inner_marginal (m r k:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (hh:0<h)
    (hStart:∀ t≤0,u t=1) (hEnd:∀ t≥1,u t=0) (x:Fin m→ℝ)
    (hx:x∈Set.univ.pi (fun _:Fin m=>Ioi (0:ℝ))) :
    (∫ y:Fin r→ℝ,compactPhysicalPartition m r k u h δ x y ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioi (0:ℝ)))) =
    ∫ y:Fin r→ℝ,splitKernel m r k u h δ (fun i=>h⁻¹*x i+1) (fun i=>h⁻¹*y i+1) :=by
  rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ)),←integral_indicator (MeasurableSet.univ_pi (fun _=>measurableSet_Ioi))]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    by_cases hy:y∈Set.univ.pi (fun _:Fin r=>Ioi (0:ℝ))
    · rw [Set.indicator_of_mem hy]
      exact compact_physical_partition_split m r k u h δ hh hStart hEnd x y (fun i=>hx i (mem_univ i)) (fun i=>hy i (mem_univ i))
    · have hy1:=mt (scale_positive_iff r h hh y).mp hy
      simp [hy,splitKernel,hy1]

/-- All-positive physical moment with split orthant measures has exactly
the earlier scaling power. -/
theorem compact_physical_partition_moment (m r k:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hh:0<h) (hStart:∀ t≤0,u t=1) (hEnd:∀ t≥1,u t=0) :
    (∫ x:Fin m→ℝ,(∫ y:Fin r→ℝ,compactPhysicalPartition m r k u h δ x y
       ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioi (0:ℝ))))^2
       ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioi (0:ℝ)))) =
    h^(m+2*r)*fullMoment m r k u h δ :=by
  rw [←actual_scaled_moment_eq m r k u h δ hh.le]
  rw [←Measure.restrict_pi_pi (μ:=fun _:Fin m=>(volume:Measure ℝ)),←integral_indicator (MeasurableSet.univ_pi (fun _=>measurableSet_Ioi))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈Set.univ.pi (fun _:Fin m=>Ioi (0:ℝ))
  · rw [Set.indicator_of_mem hx,scaled_inner_marginal m r k u h δ hh hStart hEnd x hx]
  · have hx1:=mt (scale_positive_iff m h hh x).mp hx
    simp [hx,splitKernel,hx1]
#print axioms compact_physical_partition_moment
end
end Erdos287.CompactPole
