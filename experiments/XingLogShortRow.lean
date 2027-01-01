import XingLCMShortRow
open scoped BigOperators
namespace Erdos287

/-- Chebyshev's explicit LCM estimate makes the short-row bound
applicable to cofactors growing logarithmically with the prime. -/
theorem xing_log_short_row (A:Finset ℕ) (Y M p K:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hpY:Y<p) (hpM:p≤M)
    (hK:M/p≤K) (hk:p>K) (hKM:K≤M) (hK0:0<K)
    (hsize:7*(K:ℝ)<Real.log (p:ℝ))
    (hA:∀ n∈A,0<n∧n≤M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∀ n∈A,¬p∣n := by
  have hKp:(0:ℝ)<K:=by exact_mod_cast hK0
  have hCp:(0:ℝ)<Nat.lcmUpto K:=by exact_mod_cast Nat.lcmUpto_pos K
  have hpsi:=Chebyshev.psi_le_const_mul_self (x:=(K:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto K] at hpsi
  have h4:Real.log 4 < 2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    have h:=Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlog:Real.log (K:ℝ)≤(K:ℝ):=by
    have hh:=Real.log_le_sub_one_of_pos hKp
    linarith
  have hsum:Real.log ((K:ℝ)*(Nat.lcmUpto K:ℝ))<Real.log (p:ℝ):=by
    rw [Real.log_mul hKp.ne' hCp.ne']
    nlinarith [mul_lt_mul_of_pos_right h4 hKp]
  have hprod:(K:ℝ)*(Nat.lcmUpto K:ℝ)<p:=(Real.log_lt_log_iff (mul_pos hKp hCp) (by exact_mod_cast hp.pos)).mp hsum
  exact xing_lcm_short_row A Y M p K hY0 hY hp hpY hpM hK hk hKM hA (by exact_mod_cast hprod) hpass

#print axioms xing_log_short_row
end Erdos287
