import Mathlib.Tactic
import Mathlib.Data.Nat.Log
namespace Erdos287
set_option maxHeartbeats 25000
set_option maxRecDepth 1000
theorem rough_ambient_log_bound (M Q W r d:ℕ)
    (hr:0<r) (hM:M≤2^(4*d*r)) (hQ:Q*W≤M):
    Nat.log 2 M≤(4*d+4)*r∧5*Nat.sqrt (Q*W)≤2^((4*d+4)*r) := by
  have hlog:Nat.log 2 M≤4*d*r:=by
    have hh:=Nat.log_mono_right (b:=2) hM
    simpa [Nat.log_pow (by decide:1<2)] using hh
  have hsq:Nat.sqrt (Q*W)≤M:=(Nat.sqrt_le_self _).trans hQ
  refine ⟨hlog.trans (by nlinarith only [hr]),?_⟩
  calc
    _≤8*M:=Nat.mul_le_mul (by decide) hsq
    _≤8*2^(4*d*r):=Nat.mul_le_mul_left _ hM
    _=2^(3+4*d*r):=(pow_add 2 3 (4*d*r)).symm
    _≤_:=Nat.pow_le_pow_right (by decide) (by nlinarith only [hr])
#print axioms rough_ambient_log_bound
end Erdos287
