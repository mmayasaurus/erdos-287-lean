import XingPolynomialTailCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
theorem xing_four_packet_tail_poly :
    (xingPacketWronskian {350,448,224,300} {390,396,198,364}).comp (X+C 1) =
       C 191321633089530 + C 218668789542260*X+C 2952911870246*X^2+
       C 15717925400*X^3+C 41024198*X^4+C 52340*X^5+C 26*X^6:=by
  norm_num [xingPacketWronskian,xingShiftProduct,Finset.prod_insert,Polynomial.derivative_mul,Polynomial.C_ofNat,
    Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.X_comp,Polynomial.C_comp]
  ring
theorem xing_four_packet_tail_sign (L:ℚ) (hL:1<L):
    (∑ x∈({390,396,198,364}:Finset ℤ),(1:ℚ)/(L+x))<
    ∑ x∈({350,448,224,300}:Finset ℤ),(1:ℚ)/(L+x):=by
  have hh:0<((xingPacketWronskian {350,448,224,300} {390,396,198,364}).comp (X+C 1)).eval (L-1):=by
    rw [xing_four_packet_tail_poly]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    have hp:0<L-1:=by linarith
    positivity
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_add_cancel,
    xing_packet_wronskian_identity _ _ L (by linarith) (by decide) (by decide)] at hh
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive {350,448,224,300} L (by linarith) (by decide))
      (xing_shift_product_positive {390,396,198,364} L (by linarith) (by decide)))).mp hh)
#print axioms xing_four_packet_tail_poly
#print axioms xing_four_packet_tail_sign
end
end Erdos287
