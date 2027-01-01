import XingPolynomialTailCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- Combine two actual disjoint protected packets (0 and 8).
All seven nonzero Wronskian coefficients are positive for the V choices. -/
theorem xing_four_packet_wr_poly :
    xingPacketWronskian {390,396,330,480} {350,448,336,468} =
      C 460301377536000 + C 66459294720000*X + C 805832323200*X^2 +
      C 4009330368*X^3 + C 9959352*X^4 + C 12280*X^5 + C 6*X^6:=by
  norm_num [xingPacketWronskian,xingShiftProduct,Finset.prod_insert,Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring
theorem xing_four_packet_wr_sign (L:ℚ) (hL:0<L):
    (∑ x∈({350,448,336,468}:Finset ℤ),(1:ℚ)/(L+x))<
    ∑ x∈({390,396,330,480}:Finset ℤ),(1:ℚ)/(L+x):=by
  have h : 0<(xingPacketWronskian {390,396,330,480} {350,448,336,468}).eval L:=by
    rw [xing_four_packet_wr_poly]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    positivity
  rw [xing_packet_wronskian_identity _ _ L hL (by decide) (by decide)] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive {390,396,330,480} L hL (by decide))
      (xing_shift_product_positive {350,448,336,468} L hL (by decide)))).mp h)
#print axioms xing_four_packet_wr_poly
#print axioms xing_four_packet_wr_sign
end
end Erdos287
