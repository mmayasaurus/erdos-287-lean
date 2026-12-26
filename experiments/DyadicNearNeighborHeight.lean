import MaximalPrimeRowPrescribed
import DyadicNeighborFactorBound
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- When x^6 is near the upper endpoint, every prime-power
factor of either neighboring number has large cofactor height. -/
theorem sixth_neighbor_height (x M p e:ℕ) (hx:2≤x)
    (hM:x^6+1≤M) (hp:p.Prime)
    (hd:p^e∣x^6-1 ∨ p^e∣x^6+1) :
    x^2≤6*(M/p^e+1) := by
  have hQ:0<p^e:=pow_pos hp.pos _
  have hbound:p^e≤6*x^4:=by
    rcases hd with hd|hd
    · have hh:=(sixth_power_neighbor_bounds x p e (by omega) hp).1 hd
      have hpow:x^3≤x^4:=Nat.pow_le_pow_right (by omega) (by decide)
      have h1:1≤x^4:=by
        have hx4:0<x^4:=by positivity
        omega
      omega
    · have hh:=(sixth_power_neighbor_bounds x p e (by omega) hp).2 hd
      have h1:1≤x^4:=by
        have hx4:0<x^4:=by positivity
        omega
      omega
  have hlt:M<p^e*(M/p^e+1):= by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (M/p^e))
  have hh: p^e*(M/p^e+1)≤(6*x^4)*(M/p^e+1):=Nat.mul_le_mul_right _ hbound
  by_contra! h
  have hhh:=Nat.mul_lt_mul_of_pos_right h (show 0<x^4 by positivity)
  have he:x^2*x^4=x^6:=by ring
  rw [he] at hhh
  nlinarith

/-- Along T=2^(6m), the active rows at T±1 have height at least
2^m once m≥4, and the dyadic scale condition t=7 suffices
as long as M<2T. -/
theorem dyadic_neighbor_height_scale (m M p:ℕ)
    (hm:4≤m) (hM:2^(6*m)+1≤M) (hp:p.Prime)
    (hd:p^Nat.log p M∣2^(6*m)-1 ∨ p^Nat.log p M∣2^(6*m)+1) :
    2^m≤M/p^Nat.log p M := by
  have he:(2^m:ℕ)^6=2^(6*m):=by rw [←pow_mul,Nat.mul_comm]
  have hx:2≤(2^m:ℕ) :=by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m by omega)
  have hh:=sixth_neighbor_height (2^m) M p (Nat.log p M) hx (by rwa [he]) hp (by rwa [he])
  have h16:16≤(2^m:ℕ):=by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hm
  by_contra! h
  have h1:M/p^Nat.log p M+1≤2^m:=by omega
  have hh':(2^m:ℕ)^2≤6*2^m:=hh.trans (Nat.mul_le_mul_left _ h1)
  nlinarith

#print axioms sixth_neighbor_height
#print axioms dyadic_neighbor_height_scale
end Erdos287
