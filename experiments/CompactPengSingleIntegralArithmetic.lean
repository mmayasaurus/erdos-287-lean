import CompactPengSingleMainSum
import CompactPengSingleNormalization
import CompactPengSingleIntegrands
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
open scoped FourierTransform
set_option maxHeartbeats 1500000
theorem compact_single_integral_arithmetic (n U D:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (m:ℕ) (C:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hm:3≤m) (hC:0≤C)
    (hN:1<N) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (hI:Integrable (compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ))) :
    let e:=compactSingleOrder n
    let W:=preSieveModulus U D
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he (e (.inl 0))
    let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
    (∫ z,compactSingleEulerIntegrand e U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      ((compactSingleNormalization n U D N*M:ℝ):ℂ):=by
  let e:=compactSingleOrder n
  let W:=preSieveModulus U D
  let i:=e (.inl 0)
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
  let f:=compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ)
  have hEq:(fun z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ))=>compactSingleEulerIntegrand e U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=
      fun z=>(frozenPrimeProduct U D^(n+1)*(Real.log N:ℂ)^(n+1))*(f z.1*f z.2*compactSingleEuler (U:=U) (D:=D) N i z.1 z.2):=by
    funext z
    unfold compactSingleEulerIntegrand compactZeroPair f i
    ring
  have hS:=compact_single_state_moment n U D u h δ N i m C hh hcap hm hC hN hu hs he hFourier hI
  have hfinite:=compact_single_decoration_sum n u h δ N W i hh hcap hN he
  have hMain:=compact_single_main_sum n u h δ N W i hh hcap hN he (preSieveModulus_pos U D)
  change (∫ z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ)),f z.1*f z.2*compactSingleEuler (U:=U) (D:=D) N i z.1 z.2)=_ at hS
  change (W.totient:ℂ)*(M:ℂ)=_ at hMain
  change (∫ z,compactSingleEulerIntegrand e U D N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) z)=_
  rw [hEq,integral_const_mul,hS]
  change _*(∑' p:PrimeDecoration (n+2) W,if (assemble p).1 i=1 ∧ (assemble p).2 i=1 then compactSingleTupleWeight n u h δ N (assemble p) else 0)=_
  rw [hfinite,←hMain,Complex.ofReal_mul,compact_single_normalization_cast]
  unfold W
  ring
#print axioms compact_single_integral_arithmetic
end
end Erdos287.CompactPole
