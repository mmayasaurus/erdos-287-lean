import CompactPengActualCellGram
import CompactPengPhysicalMarginalSum
import CompactPengPhysicalScaleMoment
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

def compactJointOrder (n:ℕ):(Fin 2⊕Fin n)≃Fin (n+2) := (Equiv.sumComm (Fin 2) (Fin n)).trans finSumFinEquiv
@[simp] theorem compactJointOrder_inl (n:ℕ) (i:Fin 2):compactJointOrder n (.inl i)=Fin.natAdd n i:=rfl
@[simp] theorem compactJointOrder_inr (n:ℕ) (i:Fin n):compactJointOrder n (.inr i)=Fin.castAdd 2 i:=rfl

def compactJointAdmissible (n:ℕ) (h δ:ℝ):Finset (Fin (n+2)→Fin (n+2)) :=
  Finset.univ.filter (fun j=>h*(∑ i:Fin (n+2),(((j i:ℕ):ℝ)+1))≤δ)

def compactJointCellDensity (n:ℕ) (u:ℝ→ℝ) (h:ℝ) : Fin (n+2)→Fin (n+2)→ℝ→ℂ:=
  fun _ j=>compactPrimitiveMellin (fun t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ))

/-- The actual marked pole equals a previously checked physical moment,
including its exact dimension-dependent scaling factor. -/
theorem compact_actual_pole_moment (n:ℕ) {N:ℝ} (hN:1<N)
    (u:ℝ→ℝ) (h δ:ℝ) (m:ℕ) (C:ℝ) (g:ℝ→ℂ) (hg:(∫ t,g t)=1)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hm:3≤m) (hC:0≤C)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C) :
    (∫ z,compactJointPoleIntegrand (compactJointOrder n) N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) g z)=
    ((h^(n+4)*fullMoment n 2 (n+1) u h δ:ℝ):ℂ) :=by
  let e:=compactJointOrder n
  let A:=compactJointAdmissible n h δ
  let f:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((compactPhysicalCell u h j t:ℝ):ℂ)
  let P:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have ha (j:Fin (n+2)):= (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
  have hb (j:Fin (n+2)):= (compact_cell_shifts_endpoint (n+2) h hh j hcap').2
  have hGram:=compact_actual_cells_gram e hN u h 1 m C (fun _ j=>compactCellA j) (fun _ j=>compactCellC j) A g hg hh hu hs he (fun _ j=>ha j) (fun _ j=>hb j) hm hC (fun _ j=>hFourier j)
  change (∫ z,compactJointPoleIntegrand e N (compactJointCellDensity n u h) A g z)=_ at hGram ⊢
  rw [hGram]
  have hMarg (v:Fin n→ℝ):
      (∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) v)=
      ((∫ y:Fin 2→ℝ,compactPhysicalPartition n 2 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 2=>volume.restrict (Ioi (0:ℝ)))):ℂ):=by
    have hS:=compact_physical_marginal_sum n 2 (n+1) u h δ hh (by push_cast; nlinarith [hcap]) hu.continuous hs he v
    rw [integral_complex_ofReal,hS]
    push_cast
    unfold A compactJointAdmissible compactMarginal e P f
    apply Finset.sum_congr rfl
    intro j hj
    simp only [compactJointOrder_inl,compactJointOrder_inr]
    push_cast
    ring
  have hM:=compact_physical_partition_moment n 2 (n+1) u h δ hh hs he
  calc
    _ = ∫ v:Fin n→ℝ,(((∫ y:Fin 2→ℝ,compactPhysicalPartition n 2 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 2=>volume.restrict (Ioi (0:ℝ))))^2:ℝ):ℂ)
      ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
      apply integral_congr_ae
      exact Eventually.of_forall fun v=>by change (∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) v)^2=_;rw [hMarg,integral_complex_ofReal];push_cast;rfl
    _ = _:=by
      rw [integral_complex_ofReal]
      rw [hM]
#print axioms compact_actual_pole_moment
end
end Erdos287.CompactPole
