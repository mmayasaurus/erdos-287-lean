import CompactPengConcreteZeroStateMoment
import CompactPengZeroNormalization
import CompactPengZeroIntegrands
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
open scoped FourierTransform
set_option maxHeartbeats 1500000
theorem compact_zero_integral_arithmetic (n U D:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (m:ℕ) (C:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hm:3≤m) (hC:0≤C)
    (hN:1<N) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (hI:Integrable (compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ))) :
    let W:=preSieveModulus U D
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f
    (∫ z,compactZeroEulerIntegrand U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      ((compactZeroNormalization (n+2) U D N*M:ℝ):ℂ):=by
  let W:=preSieveModulus U D
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f
  let f:=compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ)
  have hEq:(fun z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ))=>compactZeroEulerIntegrand U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      fun z=>(frozenPrimeProduct U D^(n+2)*(Real.log N:ℂ)^(n+2))*(f z.1*f z.2*compactZeroEuler (U:=U) (D:=D) N z.1 z.2):=by
    funext z
    unfold compactZeroEulerIntegrand compactZeroPair f
    ring
  have hS:=compact_zero_state_moment n U D u h δ N m C hh hcap hm hC hN hu hs he hFourier hI
  have hMain:=compact_zero_main_sum n u h δ N W hh hcap hN he (preSieveModulus_pos U D)
  change (∫ z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ)),f z.1*f z.2*compactZeroEuler (U:=U) (D:=D) N z.1 z.2)=_ at hS
  change ((W:ℂ)*(M:ℂ))=_ at hMain
  change (∫ z,compactZeroEulerIntegrand U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=_
  rw [hEq,integral_const_mul,hS,←hMain,Complex.ofReal_mul,compact_zero_normalization_cast]
  unfold W
  ring
#print axioms compact_zero_integral_arithmetic
end
end Erdos287.CompactPole
