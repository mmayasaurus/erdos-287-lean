import XingExternalAdditionBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If every allowed exterior addition is in a prescribed pool,
that pool must pay the terminal group mass cost in addition to
the desired net gain. -/
theorem xing_external_available_cap (A B R P:Finset ℕ) (G:Finset ℕ) (a M:ℕ)
    (hM:0<M) (ha:0<a) (hAb:∀ n∈A,0<n∧n≤M)
    (hBb:∀ n∈B,a≤n)
    (hrows:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hcount:G.card≤2*((A\B)\R).card)
    (hpool:(B\A)\R⊆P):
    (∑ n∈B,(1:ℚ)/n)≤(∑ n∈A,(1:ℚ)/n)+(P.card:ℚ)/a-(G.card:ℚ)/(2*(M:ℚ)) := by
  have h:=xing_external_addition_budget A B R G a M hM ha hAb hBb hrows hcount
  have hc:(((B\A)\R).card:ℚ)≤P.card:=by exact_mod_cast Finset.card_le_card hpool
  have haq:(0:ℚ)<a:=by positivity
  have hh:((∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)+(G.card:ℚ)/(2*(M:ℚ)))
      ≤ (P.card:ℚ)/a:= (le_div_iff₀ haq).mpr (by simpa [mul_comm] using h.trans hc)
  linarith
#print axioms xing_external_available_cap
end
end Erdos287
