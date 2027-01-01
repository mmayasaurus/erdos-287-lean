import XingNarrowExchangeArbitraryFrozen
namespace Erdos287
/-- A common local modification span induces narrow cofactor
geometry for a prime-power row without a separate assumption.
Use the least possible cofactor and rounded width. -/
theorem xing_cofactor_span (a L q n:ℕ) (hq:0<q) (hn:a≤n∧n≤a+L):
    a/q≤n/q∧n/q≤a/q+(L/q+1) := by
  refine ⟨Nat.div_le_div_right hn.1,?_⟩
  have h1:=Nat.mod_add_div a q
  have h2:=Nat.mod_add_div L q
  have ha:=Nat.mod_lt a hq
  have hl:=Nat.mod_lt L hq
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  calc
    n≤a+L:=hn.2
    _=q*(a/q+L/q)+(a%q+L%q):=by rw [Nat.mul_add];omega
    _<(a/q+(L/q+1)+1)*q:=by
      have hd:a/q*q=q*(a/q):=Nat.mul_comm _ _
      have he:L/q*q=q*(L/q):=Nat.mul_comm _ _
      simp only [Nat.add_mul,Nat.one_mul]
      rw [hd,he,Nat.mul_add q (a/q) (L/q)]
      omega
#print axioms xing_cofactor_span
end Erdos287
