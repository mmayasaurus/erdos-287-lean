import Mathlib.Tactic
namespace Erdos287
/-- Retaining Peng's exact finite number k(k/G−1) of ordered
within-group pairs rather than replacing k/G−1 by k/G cannot
improve the classical level barrier when T≤bk/2. -/
theorem finite_pair_correction_no_gain (G k T b:ℝ)
    (hG:0<G) (hk:0<k) (hT:0<T) (hb:0<b) (hsmall:2*T≤b*k):
    2/b≤G/T+(2/b)*(1-G/k) := by
  have hh:(2/b)*(G/k)≤G/T:=by
    apply (le_div_iff₀ hT).2
    have h1:2*T/(b*k)≤1:=(div_le_iff₀ (mul_pos hb hk)).2 (by simpa using hsmall)
    have h2:=mul_le_mul_of_nonneg_left h1 hG.le
    convert h2 using 1 <;> field_simp <;> ring
  linarith
theorem finite_pair_classical_barrier (G d k T b:ℝ)
    (hG:0<G) (hd:0<d) (hk:0<k) (hT:0<T) (hb:0<b)
    (hgeom:G<4*d) (hBV:b≤1/2) (hsmall:2*T≤b*k):
    ¬G/T+(2/b)*(1-G/k)<G/d := by
  intro h
  have hh:=finite_pair_correction_no_gain G k T b hG hk hT hb hsmall
  have ht:2/b<G/d:=hh.trans_lt h
  have hcross:2*d<G*b:=(div_lt_div_iff₀ hb hd).mp ht
  nlinarith [mul_le_mul_of_nonneg_left hBV hG.le]
#print axioms finite_pair_correction_no_gain
#print axioms finite_pair_classical_barrier
end Erdos287
