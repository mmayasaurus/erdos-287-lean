import Mathlib.Data.Nat.Log
import Mathlib.Tactic
namespace Erdos287
theorem top_dyadic_in_wide_interval (a M:ℕ) (hM:2≤M) (hwide:2*a≤M):
    ∃ e:ℕ,0<e∧a≤2^e∧2^e≤M∧M<2*2^e ∧ 2^e%2=0 := by
  let e:=Nat.log 2 M
  have he:0<e:=Nat.log_pos (by decide : 1<2) hM
  have hu:2^e≤M:=Nat.pow_log_le_self 2 (show M≠0 by omega)
  have hM':M<2*2^e:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide : 1<2) M
    rw [show Nat.log 2 M=e by rfl,pow_succ] at hh
    simpa only [mul_comm] using hh
  have ha:a≤2^e:=by
    by_contra! hn
    have hh:=Nat.mul_le_mul_left 2 (show 2^e+1≤a by omega)
    omega
  have hmod:2^e%2=0:=Nat.mod_eq_zero_of_dvd (by
    have hh:2^1∣(2:ℕ)^e:=pow_dvd_pow 2 (by omega)
    simpa using hh)
  exact ⟨e,he,ha,hu,hM',hmod⟩
#print axioms top_dyadic_in_wide_interval
end Erdos287
