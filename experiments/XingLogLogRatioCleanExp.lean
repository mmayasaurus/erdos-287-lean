import XingLogLogMarginPure
open scoped BigOperators
namespace Erdos287
/-- Clean quantitative lower endpoint ratio. In particular any
counterexample must have M/a>e eventually, with an explicit
growing-log-log coefficient in the correction to e. -/
theorem xing_loglog_ratio_clean_exp :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      Real.exp 1*(1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(128*Real.log M))*(a:ℝ)≤M := by
  obtain ⟨B,hB⟩:=xing_loglog_lower_clean
  refine ⟨max B 2,?_⟩
  intro M hM a ys hx hm
  have hm0:(0:ℝ)<M:=by exact_mod_cast (show 0<M by have h:2≤M:=(le_max_right _ _).trans hM;omega)
  have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by have:=hx.2.1 a (by simp);omega)
  have h:=hB M ((le_max_left _ _).trans hM) a ys hx hm
  let d:=((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(128*Real.log M)
  have hh:1+d≤Real.log ((M:ℝ)/a):=by rw [Real.log_div hm0.ne' ha0.ne'];exact h
  have hex:Real.exp (1+d)≤(M:ℝ)/a:=(Real.le_log_iff_exp_le (div_pos hm0 ha0)).mp hh
  rw [Real.exp_add] at hex
  have hs:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos 1).le
  have hs':Real.exp 1*(1+d)≤(M:ℝ)/a:=by
    exact (by simpa [add_comm] using hs : Real.exp 1*(1+d)≤Real.exp 1*Real.exp d).trans hex
  exact (le_div_iff₀ ha0).mp hs'
#print axioms xing_loglog_ratio_clean_exp
end Erdos287
