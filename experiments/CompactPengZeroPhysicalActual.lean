import CompactPengZeroPhysicalAssemble
import CompactPengSafeCellData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
theorem compact_zero_physical_actual (n:ℕ) {N:ℝ} (hN:1<N)
    (u:ℝ→ℝ) (h δ:ℝ) (m:ℕ) (C:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hm:3≤m) (hC:0≤C)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C):
    (∫ z,compactZeroPoleIntegrand N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      ((h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ:ℝ):ℂ):=by
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have hdata (j:Fin (n+2)):=compact_safe_cell_data u h (compactCellA j) (compactCellC j) 1 m C hh hu hs he
    (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
    (compact_cell_shifts_endpoint (n+2) h hh j hcap').2 hm hC (hFourier j)
  exact compact_zero_physical_assemble n hN u h δ hh hcap hu.continuous hs he
    (fun i j=>(hdata j).2.2.1) (fun i j=>(hdata j).2.2.2.1)
    (fun i j=>(hdata j).2.2.2.2.1) (fun i j=>(hdata j).2.2.2.2.2)
#print axioms compact_zero_physical_actual
end
end Erdos287.CompactPole
