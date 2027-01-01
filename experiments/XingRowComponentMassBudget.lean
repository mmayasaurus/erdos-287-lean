import XingRowGroupedTerminalBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Convert a terminal-component count into a positive lower bound
on the reciprocal mass removed outside those components. -/
theorem xing_component_external_mass (G E:Finset ℕ) (M:ℕ)
    (hM:0<M) (hE:∀ n∈E,0<n∧n≤M)
    (hc:G.card≤2*E.card):
    (G.card:ℚ)/(2*(M:ℚ))≤∑ n∈E,(1:ℚ)/n := by
  have hp:(0:ℚ)<M:=by positivity
  have hcount:(G.card:ℚ)≤2*(E.card:ℚ):=by exact_mod_cast hc
  calc
    _≤(2*(E.card:ℚ))/(2*(M:ℚ)):=(div_le_div_iff_of_pos_right (by positivity)).mpr hcount
    _= (E.card:ℚ)*(1/(M:ℚ)):=by field_simp
    _=∑ n∈E,(1:ℚ)/M:=by simp
    _≤_:=Finset.sum_le_sum (fun n hn=>by
      have hnq:(0:ℚ)<n:=by exact_mod_cast (hE n hn).1
      have hm:(n:ℚ)≤M:=by exact_mod_cast (hE n hn).2
      exact one_div_le_one_div_of_le hnq hm)
#print axioms xing_component_external_mass
end
end Erdos287
