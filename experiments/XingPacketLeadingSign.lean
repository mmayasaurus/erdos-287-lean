import XingLeadingTermPolynomial
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- An actual coefficient-dependent certificate for arbitrary packet sizes.
The required translation depends on the ratio of lower coefficients to
the leading coefficient of the Wronskian. -/
theorem xing_packet_leading_sign (S T:Finset ℤ) (L B:ℚ) (d:ℕ)
    (hL:1≤L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hdeg:(xingPacketWronskian S T).natDegree≤d)
    (hcoef:0<(xingPacketWronskian S T).coeff d)
    (hB:(∑ i∈Finset.range d,|(xingPacketWronskian S T).coeff i|)≤B)
    (hgate:B<(xingPacketWronskian S T).coeff d*L):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have hp:0<L:=by linarith
  have h:=xing_polynomial_leading_tail (xingPacketWronskian S T) L B d hL hdeg hcoef hB hgate
  rw [xing_packet_wronskian_identity _ _ L hp hS hT] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive S L hp hS) (xing_shift_product_positive T L hp hT))).mp h)
#print axioms xing_packet_leading_sign
end
end Erdos287
