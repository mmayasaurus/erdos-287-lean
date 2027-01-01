import XingPolynomialTwoBlockCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- For an arbitrary pair of packets, a single negative-to-positive
coefficient transition means a positive comparison can never reverse
at larger translations. -/
theorem xing_packet_positive_persists (S T:Finset ℤ) (L0 L:ℚ) (d N:ℕ)
    (hL0:0<L0) (hL:L0≤L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hdeg:(xingPacketWronskian S T).natDegree<N) (hd:d≤N)
    (hlo:∀ i<d,(xingPacketWronskian S T).coeff i≤0)
    (hhi:∀ i≥d,0≤(xingPacketWronskian S T).coeff i)
    (h0:(∑ x∈T,(1:ℚ)/(L0+x))<∑ x∈S,(1:ℚ)/(L0+x)):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have hp:0<L:=hL0.trans_le hL
  have h0':0<(xingPacketWronskian S T).eval L0:=by
    rw [xing_packet_wronskian_identity S T L0 hL0 hS hT]
    exact mul_pos (sub_pos.mpr h0) (mul_pos (xing_shift_product_positive S L0 hL0 hS) (xing_shift_product_positive T L0 hL0 hT))
  have h:=xing_polynomial_one_turn_positive _ L0 L d N hL0 hL hdeg hd hlo hhi h0'
  rw [xing_packet_wronskian_identity S T L hp hS hT] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive S L hp hS) (xing_shift_product_positive T L hp hT))).mp h)
#print axioms xing_packet_positive_persists
end
end Erdos287
