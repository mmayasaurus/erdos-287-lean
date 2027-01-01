import XingPolynomialSignCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- Even when lower coefficients are negative, an exact shift can
certify positive evaluation on the entire remaining half-line. -/
theorem xing_polynomial_shift_positive (P:Polynomial ℚ) (L B:ℚ)
    (hL:B<L)
    (hn:∀ i,0≤(P.comp (X+C B)).coeff i)
    (hp:∃ j≤(P.comp (X+C B)).natDegree,0<(P.comp (X+C B)).coeff j):
    0<P.eval L:=by
  have h:=xing_polynomial_positive_eval (P.comp (X+C B)) (L-B) (by linarith) hn hp
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_add_cancel] at h
  exact h
theorem xing_packet_tail_positive (S T:Finset ℤ) (L B:ℚ)
    (hL:0<L) (hLB:B<L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hn:∀ i,0≤((xingPacketWronskian S T).comp (X+C B)).coeff i)
    (hp:∃ j≤((xingPacketWronskian S T).comp (X+C B)).natDegree,
      0<((xingPacketWronskian S T).comp (X+C B)).coeff j):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have h:=xing_polynomial_shift_positive (xingPacketWronskian S T) L B hLB hn hp
  rw [xing_packet_wronskian_identity S T L hL hS hT] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive S L hL hS) (xing_shift_product_positive T L hL hT))).mp h)
#print axioms xing_polynomial_shift_positive
#print axioms xing_packet_tail_positive
end
end Erdos287
