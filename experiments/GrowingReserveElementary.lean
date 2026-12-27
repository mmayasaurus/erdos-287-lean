import LogarithmicReserveScale
open scoped BigOperators
namespace Erdos287
/-- A simple real logarithmic upper bound makes the previous
criterion explicit directly in log M, provided K is not too
large compared with sqrt M. -/
theorem log_growth_reserve_sufficient (M K:ℕ)
    (hK:0<K) (hD:0<M/K)
    (hKsmall:16*K^2≤M/K)
    (hdec:((M:ℕ):ℝ)≤2*(K:ℝ)*((M/K:ℕ):ℝ))
    (hfactor:Real.log (2*(K:ℝ))≤Real.log (M:ℝ)/2)
    (hlog:8*(Real.log 4+4)*(K:ℝ)≤Real.log (M:ℝ)):
    4*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))≤((M/K:ℕ):ℝ):=by
  have hKp:(0:ℝ)<K:=by exact_mod_cast hK
  have hDp:(0:ℝ)<((M/K:ℕ):ℝ):=by exact_mod_cast hD
  have hMp:(0:ℝ)<M:=by exact_mod_cast (show 0<M by exact (hD.trans_le (Nat.div_le_self M K)))
  have h:= (Real.log_le_log_iff hMp (mul_pos (by positivity) hDp)).mpr hdec
  rw [Real.log_mul (by positivity) hDp.ne'] at h
  apply log_reserve_budget_sufficient M K hK hD _ hKsmall
  push_cast
  linarith
#print axioms log_growth_reserve_sufficient
end Erdos287
