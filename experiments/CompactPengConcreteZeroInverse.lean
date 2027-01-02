import CompactPengConcreteMarkedInverse
import CompactPengZeroStateIntegral
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

/-- The unmarked coefficient uses the same physical cells and inverse
Mellin data as the marked coefficients; no artificial prime restriction. -/
theorem compact_concrete_zero_inverse (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (m:ℕ) (C:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hm:3≤m) (hC:0≤C)
    (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (d:Fin (n+2)→ℕ):
    (∫ s:Fin (n+2)→ℝ,compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ) s*divisorMellinFactor N d s)=
      (compactJointRealCoefficient n u h δ N d:ℂ):=by
  let f:=compactJointCellDensity n u h
  let P:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have hR (i j:Fin (n+2)):
      (∫ s,f i j s*oneDivisorFactor N (d i) s)=(ArithmeticFunction.moebius (d i):ℂ)*P i j (Real.log (d i)/Real.log N) :=
    compact_safe_cell_coeff_data u h (compactCellA j) (compactCellC j) 1 N m C hh hu he
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').2 hm hC (hFourier j) (d i)
  have hM (i j:Fin (n+2)):Integrable (f i j):=
    (compact_safe_cell_data u h (compactCellA j) (compactCellC j) 1 m C hh hu hs he
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').2 hm hC (hFourier j)).2.1
  have hi (i j:Fin (n+2)):Integrable (fun s=>f i j s*oneDivisorFactor N (d i) s):=by
    apply Integrable.mono' ((hM i j).norm.const_mul (‖(ArithmeticFunction.moebius (d i):ℂ)‖*Real.exp (-(Real.log (d i)/Real.log N))))
    · exact (hM i j).aestronglyMeasurable.mul (compact_one_divisor_continuous N (d i)).aestronglyMeasurable
    · exact Eventually.of_forall fun s=>by rw [norm_mul,compact_factor_bounded]; simp [mul_comm]
  rw [compact_tensor_coefficient f P (compactJointAdmissible n h δ) d N hi hR]
  unfold compactJointRealCoefficient
  push_cast
  rfl
#print axioms compact_concrete_zero_inverse
end
end Erdos287.CompactPole
