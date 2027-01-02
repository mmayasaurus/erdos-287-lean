import CompactPengZeroPoleNormalize
import CompactPengZeroPhysicalMarginal
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 2000000
theorem compact_zero_physical_assemble (n:ℕ) {N:ℝ} (hN:1<N)
    (u:ℝ→ℝ) (h δ:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:Continuous u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD:∀ i j,Integrable (fun s=>compactJointCellDensity n u h i j s*compactFrequency s))
    (hb:∀ (i j:Fin (n+2)) t,0<t→(compactPhysicalCell u h j t:ℂ)=∫ s,compactJointCellDensity n u h i j s*compactFrequency s*compactMellinExponential t s)
    (hc:∀ (i j:Fin (n+2)),Continuous (fun t=>(compactPhysicalCell u h j t:ℂ)))
    (hS:∀ (i j:Fin (n+2)),HasCompactSupport (fun t=>(compactPhysicalCell u h j t:ℂ))):
    (∫ z,compactZeroPoleIntegrand N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      ((h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ:ℝ):ℂ):=by
  have heq:=funext (compact_zero_pole_normalize hN (compactJointCellDensity n u h) (compactJointAdmissible n h δ))
  rw [heq,compact_zero_gram_combine (compactJointCellDensity n u h)
      (fun _ j t=>(compactPhysicalCell u h j t:ℂ)) (compactJointAdmissible n h δ) hD hb hc hS]
  calc
    _ = ∫ v:Fin (n+2)→ℝ,(((∫ y:Fin 0→ℝ,compactPhysicalPartition (n+2) 0 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 0=>volume.restrict (Ioi (0:ℝ))))^2:ℝ):ℂ) ∂Measure.pi (fun _:Fin (n+2)=>volume.restrict (Ioi (0:ℝ))) :=by
      apply integral_congr_ae
      exact Eventually.of_forall fun v=>by
        dsimp
        rw [compact_zero_physical_marginal n u h δ hh hcap hu hs he]
        rw [integral_complex_ofReal]
        push_cast
        rfl
        
    _ = _:=by
      rw [integral_complex_ofReal,compact_physical_partition_moment (n+2) 0 (n+1) u h δ hh hs he]
#print axioms compact_zero_physical_assemble
end
end Erdos287.CompactPole
