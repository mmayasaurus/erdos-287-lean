import XingShiftPairQuadratic
namespace Erdos287
/-- If a quadratic has positive leading coefficient, nonnegative
linear coefficient and a possibly negative constant, the sign
is already fixed once the first two terms dominate the constant. -/
theorem xing_shift_pair_sign_tail (a b c d L L0:ℚ)
    (hL0:0≤L0) (hL:L0≤L)
    (ha:0<L0+a) (hb:0<L0+b) (hc:0<L0+c) (hd:0<L0+d)
    (h2:0≤c+d-a-b) (h1:0≤2*(c*d-a*b))
    (h0:0<(c+d-a-b)*L0^2+2*(c*d-a*b)*L0+(a+b)*c*d-(c+d)*a*b):
    1/(L+c)+1/(L+d)<1/(L+a)+1/(L+b):=by
  apply xing_shift_pair_positive_quadratic a b c d L <;> try linarith
  have hs:L0^2≤L^2:=pow_le_pow_left₀ hL0 hL _
  have hq:=mul_le_mul_of_nonneg_left hs h2
  have hl:=mul_le_mul_of_nonneg_left hL h1
  linarith
/-- The second actual protected packet has a negative constant in its
quadratic, but its sign becomes positive by translation 1. -/
theorem xing_protected_pair_one_tail (L:ℚ) (hL:1≤L):
    1/(L+198)+1/(L+364)<1/(L+224)+1/(L+300):=by
  apply xing_shift_pair_sign_tail 224 300 198 364 L 1
  <;> norm_num <;> linarith
#print axioms xing_shift_pair_sign_tail
#print axioms xing_protected_pair_one_tail
end Erdos287
