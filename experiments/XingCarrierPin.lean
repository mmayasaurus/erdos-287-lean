import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Int
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Integer form of Xing's nearest-multiple argument (Lemma 4). -/
theorem nearest_carrier_pin (m d h N k:ℤ) (hm:0<m)
    (hN:2*|h-m*N|≤m) (hk:2*|h-m*d*k|<m):
    N=d*k := by
  have hab:|m*(N-d*k)|≤|h-m*N|+|h-m*d*k|:=by
    rw [show m*(N-d*k)=(h-m*d*k)-(h-m*N) by ring]
    exact (abs_sub (h-m*d*k) (h-m*N)).trans (by rw [add_comm])
  have hlt:|m*(N-d*k)|<m:=by linarith
  rw [abs_mul,abs_of_pos hm] at hlt
  by_contra hn
  have hz:0 < |N-d*k| :=abs_pos.mpr (sub_ne_zero.mpr hn)
  have hpos:1≤|N-d*k|:=by omega
  have hle:=mul_le_mul_of_nonneg_left hpos hm.le
  rw [mul_one] at hle
  exact (not_lt_of_ge hle) hlt

theorem missing_power_error (m d h N k q:ℤ) (hm:0<m)
    (hN:2*|h-m*N|≤m) (hq:q∣m*d) (hmiss:¬q∣m*N):
    m≤2*|h-m*d*k| := by
  by_contra! ht
  have hp:=nearest_carrier_pin m d h N k hm hN ht
  apply hmiss
  rw [hp,←mul_assoc]
  exact dvd_mul_of_dvd_left hq k

#print axioms nearest_carrier_pin
#print axioms missing_power_error
end Erdos287
