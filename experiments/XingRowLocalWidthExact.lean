import XingSparseRowLocalRepair
namespace Erdos287
/-- A span containing only multiples of q can be rounded using
the first and last possible multiples, with no wasted extra
cofactor. This sharper width is useful when q is larger than
the support span. -/
theorem xing_cofactor_span_exact (a L q n:ℕ) (hq:0<q)
    (hn:a≤n∧n≤a+L) (hdiv:q∣n):
    (a+q-1)/q≤n/q∧n/q≤(a+L)/q := by
  refine ⟨?_,Nat.div_le_div_right hn.2⟩
  have he:=Nat.div_mul_cancel hdiv
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,he]
  omega
#print axioms xing_cofactor_span_exact
end Erdos287
