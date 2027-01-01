import XingExternalMassBudgetGap
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A desired positive mass gain imposes a lower bound on the
number of available exterior additions after accounting for the
terminal-component removal cost. -/
theorem xing_external_addition_budget (A B R:Finset ℕ) (G:Finset ℕ) (a M:ℕ)
    (hM:0<M) (ha:0<a) (hAb:∀ n∈A,0<n∧n≤M)
    (hBb:∀ n∈B,a≤n)
    (hrows:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hcount:G.card≤2*((A\B)\R).card):
    (a:ℚ)*((∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)+(G.card:ℚ)/(2*(M:ℚ)))
      ≤ (((B\A)\R).card:ℚ) := by
  let F:=(B\A)\R
  have h:=xing_external_mass_budget_gap A B R G M hM hAb hrows hcount
  have hF:∑ n∈F,(1:ℚ)/n≤(F.card:ℚ)/(a:ℚ):=by
    calc
      _≤∑ n∈F,(1:ℚ)/a:=Finset.sum_le_sum (fun n hn=>by
        have hh:a≤n:=hBb n (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1
        have haq:(0:ℚ)<a:=by positivity
        have hq:(a:ℚ)≤n:=by exact_mod_cast hh
        exact one_div_le_one_div_of_le haq hq)
      _=_:=by simp [div_eq_mul_inv]
  have haq:(0:ℚ)<a:=by positivity
  have h' := (le_div_iff₀ haq).mp (h.trans hF)
  simpa [mul_comm] using h'
#print axioms xing_external_addition_budget
end
end Erdos287
