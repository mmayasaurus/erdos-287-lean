import Mathlib.Tactic
namespace Erdos287
/-- For two reciprocal pairs, the sign is determined by a single
quadratic with coefficients computed from their sums and products. -/
theorem xing_shift_pair_quadratic (a b c d L:ℚ)
    (ha:0<L+a) (hb:0<L+b) (hc:0<L+c) (hd:0<L+d):
    ((1/(L+a)+1/(L+b))-(1/(L+c)+1/(L+d))) *
      ((L+a)*(L+b)*(L+c)*(L+d)) =
      (c+d-a-b)*L^2+2*(c*d-a*b)*L+(a+b)*c*d-(c+d)*a*b:=by
  field_simp
  <;> ring
theorem xing_shift_pair_positive_quadratic (a b c d L:ℚ)
    (ha:0<L+a) (hb:0<L+b) (hc:0<L+c) (hd:0<L+d):
    (c+d-a-b)*L^2+2*(c*d-a*b)*L+(a+b)*c*d-(c+d)*a*b>0 →
    1/(L+c)+1/(L+d)<1/(L+a)+1/(L+b):=by
  intro h
  have hh:=xing_shift_pair_quadratic a b c d L ha hb hc hd
  have hp:0<(L+a)*(L+b)*(L+c)*(L+d):=by positivity
  have hpos:0<((1/(L+a)+1/(L+b))-(1/(L+c)+1/(L+d))) *
      ((L+a)*(L+b)*(L+c)*(L+d)):=by rw [hh];exact h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hp).mp hpos)
/-- The first protected packet, from bpU 0 and bpV 0 in the exact
radix experiment. The sign persists at every nonnegative translation. -/
theorem xing_protected_pair_translation (L:ℚ) (hL:0≤L):
    1/(L+350)+1/(L+448)<1/(L+390)+1/(L+396):=by
  apply xing_shift_pair_positive_quadratic 390 396 350 448 L <;> try linarith
  norm_num
  nlinarith [sq_nonneg L]
#print axioms xing_shift_pair_quadratic
#print axioms xing_shift_pair_positive_quadratic
#print axioms xing_protected_pair_translation
end Erdos287
