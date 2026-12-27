import LogGrowingReserve
open scoped BigOperators
namespace Erdos287
/-- Explicit logarithmic-growth criterion: with D=M/K, require
2K(log4+4)≤(log D)/2 and 16K²≤D. Then the exponential
budget needed for the top prime pool is automatically satisfied. -/
theorem log_reserve_budget_sufficient (M K:ℕ)
    (hK:0<K) (hD:0<M/K)
    (hlog:(Real.log 4+4)*(2*K:ℕ)≤Real.log ((M/K:ℕ):ℝ)/2)
    (hsq:16*K^2≤M/K):
    4*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))≤((M/K:ℕ):ℝ):=by
  let D:ℝ:=((M/K:ℕ):ℝ)
  have hDp:0<D:=by dsimp [D];exact_mod_cast hD
  have hKp:0<(K:ℝ):=by exact_mod_cast hK
  have he:Real.exp ((Real.log 4+4)*(2*K:ℕ))≤Real.sqrt D:=by
    have he:=Real.exp_le_exp.mpr hlog
    have hhalf:Real.exp (Real.log D/2)=Real.sqrt D:=by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hDp]
      congr 1
      ring
    exact he.trans (le_of_eq hhalf)
  have hs:(4*(K:ℝ))^2≤D:=by
    have hq:16*(K:ℝ)^2≤D:=by dsimp [D];exact_mod_cast hsq
    nlinarith only [hq]
  have hroot:4*(K:ℝ)≤Real.sqrt D:=by
    apply (Real.le_sqrt (by positivity) hDp.le).mpr
    exact hs
  have h1:=mul_le_mul_of_nonneg_left he (by positivity : 0≤4*(K:ℝ))
  have h2:=mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg D)
  have hh:Real.sqrt D*Real.sqrt D=D:=Real.mul_self_sqrt hDp.le
  change 4*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))≤D
  linarith

theorem logarithmic_reserve_pruning (S:Finset ℕ) (a M K:ℕ)
    (hK:0<K) (ha:2*a<M) (hD:0<M/K)
    (hlog:(Real.log 4+4)*(2*K:ℕ)≤Real.log ((M/K:ℕ):ℝ)/2)
    (hsq:16*K^2≤M/K)
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    (halfPrimePool (M/K)).card≤
      ((Finset.Icc a M).filter (fun n=>K∣n∧n∉S)).card:=
  growing_reserve_pruning_count S a M K hK ha (log_reserve_budget_sufficient M K hK hD hlog hsq) hS hgrid
#print axioms log_reserve_budget_sufficient
#print axioms logarithmic_reserve_pruning
end Erdos287
