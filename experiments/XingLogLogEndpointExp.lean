import XingIntegralEndpointLogLog
open scoped BigOperators
namespace Erdos287
/-- An explicit stronger necessary lower ratio, expressed directly
as an exponential rather than a difference of logarithms. -/
theorem xing_loglog_endpoint_exp :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      Real.exp (1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(64*Real.log M)-(a:ℝ)⁻¹)*(a:ℝ)≤M := by
  obtain ⟨B,hB⟩:=xing_counterexample_loglog_lower
  refine ⟨max B 1,?_⟩
  intro M hM a ys hx hm
  have hM0:(0:ℝ)<M:=by exact_mod_cast (show 0<M by have h:1≤M:=(le_max_right _ _).trans hM;omega)
  have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by have:=hx.2.1 a (by simp);omega)
  have h:=hB M ((le_max_left _ _).trans hM) a ys hx hm
  have he:1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(64*Real.log M)-(a:ℝ)⁻¹≤Real.log ((M:ℝ)/a):=by
    rw [Real.log_div hM0.ne' ha0.ne']
    linarith
  exact (le_div_iff₀ ha0).mp ((Real.le_log_iff_exp_le (div_pos hM0 ha0)).mp he)
#print axioms xing_loglog_endpoint_exp
end Erdos287
