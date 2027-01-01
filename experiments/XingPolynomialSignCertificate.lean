import XingReciprocalLogDerivative
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- A polynomial of nonnegative coefficients with one positive coefficient
has strictly positive evaluation at every positive argument. -/
theorem xing_polynomial_positive_eval (P:Polynomial ℚ) (L:ℚ)
    (hL:0<L) (hn:∀ i,0≤P.coeff i) (hp:∃ j≤P.natDegree,0<P.coeff j):
    0<P.eval L:=by
  rw [Polynomial.eval_eq_sum_range]
  obtain ⟨j,hj,hjpos⟩:=hp
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hn i) (pow_nonneg hL.le _)
  · exact ⟨j,Finset.mem_range.mpr (by omega),mul_pos hjpos (pow_pos hL _)⟩
def xingPacketWronskian (S T:Finset ℤ):Polynomial ℚ :=
  (xingShiftProduct S).derivative*xingShiftProduct T -
    (xingShiftProduct T).derivative*xingShiftProduct S
theorem xing_packet_wronskian_identity (S T:Finset ℤ) (L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x):
    (xingPacketWronskian S T).eval L =
      ((∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))) *
      ((xingShiftProduct S).eval L*(xingShiftProduct T).eval L):=by
  unfold xingPacketWronskian
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
    xing_shift_product_log_derivative S L hL hS,xing_shift_product_log_derivative T L hL hT]
  ring
theorem xing_packet_wronskian_positive (S T:Finset ℤ) (L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hn:∀ i,0≤(xingPacketWronskian S T).coeff i)
    (hp:∃ j≤(xingPacketWronskian S T).natDegree,0<(xingPacketWronskian S T).coeff j):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have h:=xing_polynomial_positive_eval _ L hL hn hp
  rw [xing_packet_wronskian_identity S T L hL hS hT] at h
  have hpos:=mul_pos (xing_shift_product_positive S L hL hS) (xing_shift_product_positive T L hL hT)
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hpos).mp h)
#print axioms xing_polynomial_positive_eval
#print axioms xing_packet_wronskian_identity
#print axioms xing_packet_wronskian_positive
end
end Erdos287
