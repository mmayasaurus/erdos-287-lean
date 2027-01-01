import XingPolynomialIntervalCertificate
import XingPacketTwoCrossingFixture
namespace Erdos287
open Polynomial
open scoped BigOperators
noncomputable section
theorem xing_two_crossing_wr :
    xingPacketWronskian twoCrossA twoCrossB =
      -C 17378338897920+C 35509200044032*X+C 824368155520*X^2+
      C 6731322624*X^3+C 21821872*X^4+C 18064*X^5-C 12*X^6:=by
  norm_num [xingPacketWronskian,xingShiftProduct,twoCrossA,twoCrossB,Finset.prod_insert,
    Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring
theorem xing_two_cross_shift1 :
    ((xingPacketWronskian twoCrossA twoCrossB).comp (X+C 1)) =
      C 18961982464180+C 37178217700680*X+C 844693235084*X^2+
      C 6818790512*X^3+C 21912012*X^4+C 17992*X^5-C 12*X^6:=by
  rw [xing_two_crossing_wr]
  norm_num [Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.neg_comp,
    Polynomial.X_comp,Polynomial.C_comp,Polynomial.C_ofNat]
  ring
/-- The exceptional sign-reversing example has a whole interval of
strictly positive reciprocal mass difference, not just one point. -/
theorem xing_two_crossing_interval_1_101 (L:ℚ) (hL:1≤L) (hW:L≤101):
    twoCrossMass twoCrossB L<twoCrossMass twoCrossA L:=by
  have hp:0<L-1+1:=by linarith
  have hx:0<((xingPacketWronskian twoCrossA twoCrossB).comp (X+C 1)).eval (L-1):=by
    rw [xing_two_cross_shift1]
    simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    have hlo:0≤L-1:=by linarith
    have hhi:L-1≤100:=by linarith
    have hp6:(L-1)^6≤(100:ℚ)^6:=pow_le_pow_left₀ hlo hhi _
    have h1:0≤37178217700680*(L-1):=by positivity
    have h2:0≤844693235084*(L-1)^2:=by positivity
    have h3:0≤6818790512*(L-1)^3:=by positivity
    have h4:0≤21912012*(L-1)^4:=by positivity
    have h5:0≤17992*(L-1)^5:=by positivity
    norm_num at hp6 ⊢
    linarith
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_add_cancel] at hx
  rw [xing_packet_wronskian_identity _ _ L (by linarith) (by decide) (by decide)] at hx
  apply sub_pos.mp
  exact (mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive twoCrossA L (by linarith) (by decide))
      (xing_shift_product_positive twoCrossB L (by linarith) (by decide)))).mp hx
#print axioms xing_two_crossing_wr
#print axioms xing_two_cross_shift1
#print axioms xing_two_crossing_interval_1_101
end
end Erdos287
