import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- The arithmetic obstruction budget on its own needs only the
height's fourth-power dyadic exponent, as in Peng's ObstructionBounds.
The proof is stated for an arbitrary numerator function obeying
the elementary factorial-derived power bound. -/
theorem compact_peng_obstruction_budget (k K H:ℕ) (B:ℕ→ℕ)
    (hk:26≤k) (hKH:K≤H) (hH:2≤H)
    (hheight:H≤2^(3*k^8+1))
    (hB:K*B K≤H^(H+2)) :
    K*B K < 2^(2^(1024*k^8)) ∧ 10000*H < 2^(2^(1024*k^8)) := by
  let A:=k^8
  have hA:8≤A:=(by norm_num:8≤2^8).trans (Nat.pow_le_pow_left (by omega) _)
  have hcoef (a:ℕ) (ha:8≤a):3*a+1<2^(a-2):=by
    induction a,ha using Nat.le_induction with
    | base => norm_num
    | succ a ha ih=>rw [show a+1-2=(a-2)+1 by omega,pow_succ];omega
  have hpow:2≤2^(3*A+1):=by simpa using Nat.pow_le_pow_right (n:=2) (by norm_num) (show 1≤3*A+1 by omega)
  have hh:H+2≤2^(3*A+2):=by
    rw [show 3*A+2=(3*A+1)+1 by omega,pow_succ]
    change H≤2^(3*A+1) at hheight
    omega
  have hE:(3*A+1)*(H+2)<2^(4*A):=by
    calc
      _<2^(A-2)*(H+2):=Nat.mul_lt_mul_of_pos_right (hcoef A hA) (by omega)
      _≤2^(A-2)*2^(3*A+2):=Nat.mul_le_mul_left _ hh
      _=_:=by rw [←pow_add];congr 1;omega
  have ht:4*A≤1024*A:=by omega
  have hE':(3*A+1)*(H+2)<2^(1024*A):=hE.trans_le (Nat.pow_le_pow_right (by norm_num) ht)
  have hA':3*A+15<2^(1024*A):=by
    have h:=Nat.lt_two_pow_self (n:=1024*A)
    omega
  constructor
  · calc
      _≤H^(H+2):=hB
      _≤(2^(3*A+1))^(H+2):=Nat.pow_le_pow_left hheight _
      _=2^((3*A+1)*(H+2)):=by rw [←pow_mul]
      _<_:=Nat.pow_lt_pow_right (by norm_num) hE'
  · calc
      _≤2^14*2^(3*A+1):=Nat.mul_le_mul (by norm_num) hheight
      _=2^(3*A+15):=by rw [←pow_add];congr 1;omega
      _<_:=Nat.pow_lt_pow_right (by norm_num) hA'

theorem compact_peng_prime_quotient (k K H M p:ℕ) (B:ℕ→ℕ)
    (hk:26≤k) (hKH:K≤H) (hH:2≤H) (hheight:H≤2^(3*k^8+1))
    (hB:K*B K≤H^(H+2)) (hmono:Monotone B)
    (hM:2^(2^(1024*k^8))≤M) (hscale:M<K*p) :
    B (M/p)<p := by
  have hbudget:K*B K≤M:=(compact_peng_obstruction_budget k K H B hk hKH hH hheight hB).1.le.trans hM
  have hp:0<p:=by nlinarith
  have hK:M/p<K:=(Nat.div_lt_iff_lt_mul hp).mpr hscale
  have hlt:B K<p:=by nlinarith
  exact (hmono hK.le).trans_lt hlt
#print axioms compact_peng_obstruction_budget
#print axioms compact_peng_prime_quotient
end Erdos287.CompactPole
