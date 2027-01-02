import CompactPengConcreteZeroInverse
import CompactPengZeroMainSum
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
open scoped FourierTransform
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_zero_state_moment (n U D:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (m:ℕ) (C:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hm:3≤m) (hC:0≤C)
    (hN:1<N) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (hI:Integrable (compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ))) :
    let W:=preSieveModulus U D
    let f:=compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ)
    (∫ z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ)),f z.1*f z.2*compactZeroEuler (U:=U) (D:=D) N z.1 z.2)=
      ∑ d∈(compactTupleBox (n+2) ⌈N⌉₊).filter (compactTupleAllowed W),compactZeroTupleWeight n u h δ N d:=by
  let W:=preSieveModulus U D
  let f:=compactTensorDensity (n+2) (compactJointCellDensity n u h) (compactJointAdmissible n h δ)
  let F:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ))→ℂ:=fun z=>f z.1*f z.2
  have hF:Integrable F:=by exact hI.mul_prod hI
  change (∫ z,F z*compactZeroEuler (U:=U) (D:=D) N z.1 z.2)=_
  rw [compact_zero_state_integral hN F hF,←compact_zero_decoration_sum n u h δ N W hh hcap hN he]
  apply tsum_congr
  intro p
  simp_rw [compact_zero_state_factorized]
  have H (d:Fin (n+2)→ℕ): (∫ s:Fin (n+2)→ℝ,f s*divisorMellinFactor N d s)=(compactJointRealCoefficient n u h δ N d:ℂ):=
    compact_concrete_zero_inverse n u h δ N m C hh hcap hm hC hu hs he hFourier d
  have heq:(fun z:((Fin (n+2)→ℝ)×(Fin (n+2)→ℝ))=> F z*
      (divisorMellinFactor N (assemble p).1 z.1*divisorMellinFactor N (assemble p).2 z.2/
        ∏ i,(Nat.lcm ((assemble p).1 i) ((assemble p).2 i):ℂ)))=
      (fun z=>(f z.1*divisorMellinFactor N (assemble p).1 z.1)*
        (f z.2*divisorMellinFactor N (assemble p).2 z.2)/
          ∏ i,(Nat.lcm ((assemble p).1 i) ((assemble p).2 i):ℂ)):=by funext z;unfold F;ring
  rw [heq,integral_div]
  change (∫ z, (f z.1*divisorMellinFactor N (assemble p).1 z.1)*(f z.2*divisorMellinFactor N (assemble p).2 z.2) ∂(volume.prod volume))/_=_
  rw [integral_prod_mul (fun s:Fin (n+2)→ℝ=>f s*divisorMellinFactor N (assemble p).1 s) (fun t:Fin (n+2)→ℝ=>f t*divisorMellinFactor N (assemble p).2 t),H,H]
  rfl
#print axioms compact_zero_state_moment
end
end Erdos287.CompactPole
