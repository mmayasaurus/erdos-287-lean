import WeakPNTFixedShell
open Filter
namespace Erdos287
/-- Express the fixed-constant family in the dimensionless defect
form. Each threshold may depend on C. -/
theorem eventual_log_defect_diverges (C:ℝ):
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      C≤(M:ℝ)*(2-(Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1))) := by
  obtain ⟨k,hk⟩:=exists_nat_gt (max (64*C) 32)
  have hk32:32≤k:=by
    exact_mod_cast (le_of_lt ((le_max_right (64*C) 32).trans_lt hk))
  obtain ⟨B,hB⟩:=eventual_fixed_log_shell k hk32
  refine ⟨max B 1,?_⟩
  intro M hM a ys hx hm
  have H:=hB M (le_trans (le_max_left _ _) hM) a ys hx hm
  have hm0:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hh:(k:ℝ)/64≤(M:ℝ)*(2-(Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1))):=by
    field_simp at H
    nlinarith
  have hkC:64*C<(k:ℝ):=(le_max_left _ _).trans_lt hk
  linarith
#print axioms eventual_log_defect_diverges
end Erdos287

