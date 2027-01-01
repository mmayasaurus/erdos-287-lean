import XingDyadicExponent
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A convenient integer power budget for the square-root cofactor loss. -/
theorem xing_dyadic_cofactor_budget (j k:ℕ) (hj:0<j) (hk:k≤j/2) :
    2*(2^k+(2^j:ℕ).sqrt+2)*60+4≤2^(j/2+10) := by
  have hs:(2^j:ℕ).sqrt≤2^(j/2+1):=by
    apply le_of_lt
    apply Nat.sqrt_lt'.mpr
    have he: j<2*(j/2+1):=by omega
    have hpow:2^j<2^(2*(j/2+1)):=Nat.pow_lt_pow_right (by decide) he
    rw [Nat.mul_comm 2, pow_mul] at hpow
    exact hpow
  have hK:2^k≤2^(j/2):=Nat.pow_le_pow_right (by decide) hk
  have hbase:0<(2:ℕ)^(j/2):=by positivity
  rw [pow_add] at hs ⊢
  norm_num at hs ⊢
  omega

/-- The prime band [2^j,2^(j+1)] gives K=2^(j/2) cofactors when
the log-scale gap is at least r+j/2+10 plus the width factor budget. -/
theorem xing_dyadic_supply_scales (z r j c:ℕ)
    (hj:0<j) (hlo:z<(r+1)*j)
    (hhi:c+r+r*j+j/2+10≤z) :
    2^z<(2^j:ℕ)^r*2^j ∧
      2^c*((2*2^j)^r*(2*(2^(j/2)+(2^j:ℕ).sqrt+2)*60+4))≤2^z := by
  constructor
  · rw [←pow_succ,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by simpa [mul_comm] using hlo)
  · calc
      _≤2^c*((2*2^j)^r*2^(j/2+10)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (xing_dyadic_cofactor_budget j (j/2) hj le_rfl))
      _=2^(c+r+r*j+j/2+10):=by rw [mul_pow,←pow_mul]; simp only [←pow_add]; congr 1; ring
      _≤_:=Nat.pow_le_pow_right (by decide) hhi

#print axioms xing_dyadic_cofactor_budget
#print axioms xing_dyadic_supply_scales
end Erdos287
