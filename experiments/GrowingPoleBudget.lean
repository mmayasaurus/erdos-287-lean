import PrunedReserveFiniteFixture
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287

/-- An explicit elementary Chebyshev bound controls the cofactor
numerator budget exponentially. A larger constant than 4 suffices
for a logarithmically growing reserve threshold. -/
theorem pole_grid_le_exp (m:ℕ):
    (poleGrid m:ℝ)≤Real.exp ((Real.log 4+4)*m) := by
  have h:=Chebyshev.psi_le_const_mul_self (x:=(m:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have he:Nat.lcmUpto m=poleGrid m:=rfl
  rw [he] at h
  have hp:0<poleGrid m:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj=>Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))
  have hq:0<(poleGrid m:ℝ):=by exact_mod_cast hp
  have hh:=Real.exp_le_exp.mpr h
  rwa [Real.exp_log hq] at hh

theorem pole_budget_upper (m:ℕ):(poleBudget m:ℝ)≤m*Real.exp ((Real.log 4+4)*m):=by
  have h:(poleBudget m)≤m*poleGrid m:=by
    unfold poleBudget
    calc
      _≤∑ j∈poleCofactors m,poleGrid m:=Finset.sum_le_sum (fun _ _=>Nat.div_le_self _ _)
      _=m*poleGrid m:=by simp [poleCofactors,Nat.card_Icc]
  have hq:(poleBudget m:ℝ)≤(m:ℝ)*(poleGrid m:ℝ):=by exact_mod_cast h
  exact hq.trans (mul_le_mul_of_nonneg_left (pole_grid_le_exp m) (by positivity))

/-- Quantitative condition for arbitrary K, unlike the fixed-K
eventual theorem: if M exceeds a simple exponential budget,
a prime in its top K-cofactor band removes its K-multiple. -/
theorem quantitative_pruned_reserve (S:Finset ℕ) (a M K p:ℕ)
    (hK:0<K) (hp:p.Prime)
    (hM:2*a<M) (hlo:M<2*(K*p)) (hhi:K*p≤M)
    (hsize:(2*(K:ℝ))*Real.exp ((Real.log 4+4)*(2*K:ℕ))<(p:ℝ))
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    K*p∉S:=by
  have hpK:K<p:=by
    have he:1≤Real.exp ((Real.log 4+4)*(2*K:ℕ)):=Real.one_le_exp (by positivity)
    have hq:(K:ℝ)≤2*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ)):=by nlinarith
    exact_mod_cast hq.trans_lt hsize
  have hm:M/p≤2*K:=by
    have hlt:M/p<2*K+1:=(Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    omega
  have hbudget:= (pole_budget_upper (2*K)).trans_lt (by simpa using hsize)
  exact complete_reserve_grid_obstruction S a M K p hp hK hpK (by omega) hhi hm (by exact_mod_cast hbudget) hS hgrid

#print axioms pole_grid_le_exp
#print axioms pole_budget_upper
#print axioms quantitative_pruned_reserve
end Erdos287
