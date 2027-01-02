import CompactPengEulerScalarJoin
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

/-- Transfer the absolute decoration sum into the capped Euler bound.
A dimension-independent majorant for a single coordinate is
sufficient; injective assembly loses no extra factor. -/
theorem compact_euler_majorant {α β:Type*} (k:ℕ) (v:ℝ)
    (E:ℂ) (D:α→ℂ) (M:β→ℝ) (assembly:α→β)
    (hv:1≤v) (hD:Summable (fun a=>‖D a‖)) (hM:Summable M)
    (hM0:∀ b,0≤M b) (hInj:Function.Injective assembly)
    (hLocal:∀ a,‖D a‖≤M (assembly a)) (hE:E=∑' a,D a)
    (hMsum:(∑' b,M b)≤((v+2)^6)^k) :
    ‖E‖≤(1+v)^(12*k) := by
  rw [hE]
  have hComp:=hM.comp_injective hInj
  have hpow: v+2≤(1+v)^2:=by nlinarith
  calc
    _≤∑' a,‖D a‖:=norm_tsum_le_tsum_norm hD
    _≤∑' a,M (assembly a):=hD.tsum_le_tsum hLocal hComp
    _≤∑' b,M b:=tsum_comp_le_tsum_of_inj hM hM0 hInj
    _≤((v+2)^6)^k:=hMsum
    _≤(((1+v)^2)^6)^k:=pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hpow _) _
    _=_:=by rw [←pow_mul,←pow_mul];congr 1;omega

#print axioms compact_euler_majorant
end Erdos287.CompactPole
