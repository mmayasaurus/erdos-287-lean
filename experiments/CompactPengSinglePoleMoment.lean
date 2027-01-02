import CompactPengGenericActualCellGram
import CompactPengActualPoleMoment
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin
open scoped FourierTransform
set_option maxHeartbeats 1500000
def compactSingleOrder (n:ℕ):(Fin 1⊕Fin (n+1))≃Fin (n+2):=(Equiv.sumComm (Fin 1) (Fin (n+1))).trans finSumFinEquiv
@[simp] theorem compactSingleOrder_inl (n:ℕ) (i:Fin 1):compactSingleOrder n (.inl i)=Fin.natAdd (n+1) i:=rfl
@[simp] theorem compactSingleOrder_inr (n:ℕ) (i:Fin (n+1)):compactSingleOrder n (.inr i)=Fin.castAdd 1 i:=rfl
theorem compact_single_pole_moment (n:ℕ) {N:ℝ} (hN:1<N)
    (u:ℝ→ℝ) (h δ:ℝ) (m:ℕ) (C:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hm:3≤m) (hC:0≤C)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C):
    let e:=compactSingleOrder n
    (∫ z:(Fin (n+2)→ℝ)×(Fin (n+2)→ℝ), (Real.log N:ℂ)^(n+1) *
      compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z.1*
      compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z.2*
      poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r))))=
    ((h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ:ℝ):ℂ):=by
  let e:=compactSingleOrder n
  let A:=compactJointAdmissible n h δ
  let f:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((compactPhysicalCell u h j t:ℝ):ℂ)
  let P:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have ha (j:Fin (n+2)):= (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
  have hb (j:Fin (n+2)):= (compact_cell_shifts_endpoint (n+2) h hh j hcap').2
  have hGram:=compact_generic_actual_cells_gram e hN u h 1 m C (fun _ j=>compactCellA j) (fun _ j=>compactCellC j) A hh hu hs he (fun _ j=>ha j) (fun _ j=>hb j) hm hC (fun _ j=>hFourier j)
  change (∫ z:(Fin (n+2)→ℝ)×(Fin (n+2)→ℝ), (Real.log N:ℂ)^(n+1) * compactTensorDensity (n+2) (compactJointCellDensity n u h) A z.1*
      compactTensorDensity (n+2) (compactJointCellDensity n u h) A z.2* poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r))))=_ at hGram ⊢
  rw [hGram]
  have hMarg (v:Fin (n+1)→ℝ):
      (∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) v)=
      ((∫ y:Fin 1→ℝ,compactPhysicalPartition (n+1) 1 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 1=>volume.restrict (Ioi (0:ℝ)))):ℂ):=by
    have hS:=compact_physical_marginal_sum (n+1) 1 (n+1) u h δ hh (by push_cast;nlinarith [hcap]) hu.continuous hs he v
    rw [integral_complex_ofReal,hS]
    push_cast
    unfold A compactJointAdmissible compactMarginal e P f
    apply Finset.sum_congr rfl
    intro j hj
    simp only [compactSingleOrder_inl,compactSingleOrder_inr]
    push_cast
    ring
  calc
    _ = ∫ v:Fin (n+1)→ℝ,(((∫ y:Fin 1→ℝ,compactPhysicalPartition (n+1) 1 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 1=>volume.restrict (Ioi (0:ℝ))))^2:ℝ):ℂ)
      ∂Measure.pi (fun _:Fin (n+1)=>volume.restrict (Ioi (0:ℝ))) :=by
      apply integral_congr_ae
      exact Eventually.of_forall fun v=>by change (∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) v)^2=_;rw [hMarg,integral_complex_ofReal];push_cast;rfl
    _ = _:=by
      rw [integral_complex_ofReal,compact_physical_partition_moment (n+1) 1 (n+1) u h δ hh hs he]
#print axioms compact_single_pole_moment
end
end Erdos287.CompactPole
