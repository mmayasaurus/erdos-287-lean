import XingGlobalBinaryScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- The natural binary scale of a quotient lies in a global interval
when the denominator-removal factor is at most 2^y. -/
theorem xing_carrier_scale_window (h y H a:ℕ)
    (ha:0<a) (hHlo:2^h≤H) (hHhi:H<2^(h+1))
    (hA:a≤2^y) (hy:y≤h) :
    ∃ z:ℕ,h-y≤z ∧ z≤h ∧ 2^z≤H/a ∧ H/a<2^(z+1) := by
  have hlo:=xing_quotient_binary_scale 0 h y H a ha hHlo hA hy
  have hv:0<H/a:=lt_of_lt_of_le (by positivity) hlo
  let z:=Nat.log 2 (H/a)
  have hzlo:h-y≤z:=Nat.le_log_of_pow_le (by decide) hlo
  have hpow:2^z≤H/a:=Nat.pow_log_le_self 2 hv.ne'
  have hhi:H/a<2^(z+1):=Nat.lt_pow_succ_log_self (by decide) _
  have hzhi:z≤h:=by
    by_contra! hh
    have ht:2^(h+1)≤H/a:=(Nat.pow_le_pow_right (by decide) (by omega : h+1≤z)).trans hpow
    exact (not_lt_of_ge (ht.trans (Nat.div_le_self _ _))) hHhi
  exact ⟨z,hzlo,hzhi,hpow,hhi⟩

#print axioms xing_carrier_scale_window
end Erdos287
