import XingNarrowMomentTransfer
namespace Erdos287
open scoped BigOperators
/-- A stable moment decoder: the difference of consecutive
weighted reciprocal moments exactly equals an integral step.
The smaller than one error still forces equality of the current
integer moment when finite precision is available. -/
theorem xing_moment_gap_decode (P Q:ℤ) (L:ℕ) (x y u v ε:ℚ)
    (hL:0<L) (hε:0≤ε)
    (hx:(L:ℚ)*x=(P:ℚ)-u) (hy:(L:ℚ)*y=(Q:ℚ)-v)
    (hxy:|x-y|≤ε) (hu:0≤u) (hv:0≤v)
    (hbound:(L:ℚ)*ε+max u v<1):
    P=Q∧|u-v|≤(L:ℚ)*ε := by
  have hLq:(0:ℚ)<L:=by exact_mod_cast hL
  have hdiff:(P:ℚ)-(Q:ℚ)=(L:ℚ)*(x-y)+(u-v):=by linarith
  have hupper:(L:ℚ)*(x-y)≤(L:ℚ)*ε:=mul_le_mul_of_nonneg_left (abs_le.mp hxy).2 hLq.le
  have hlower:-(L:ℚ)*ε≤(L:ℚ)*(x-y):=by
    have hh:=mul_le_mul_of_nonneg_left (abs_le.mp hxy).1 hLq.le
    linarith
  have hP:P=Q:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh:(P:ℚ)+1≤(Q:ℚ):=by exact_mod_cast (show P+1≤Q by omega)
      linarith [le_max_right u v]
    · have hh:(Q:ℚ)+1≤(P:ℚ):=by exact_mod_cast (show Q+1≤P by omega)
      linarith [le_max_left u v]
  refine ⟨hP,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [hP,sub_self] at hdiff
    linarith
  · rw [hP,sub_self] at hdiff
    linarith
#print axioms xing_moment_gap_decode
end Erdos287
