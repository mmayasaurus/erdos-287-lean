import XingPolynomialSignCertificate
namespace Erdos287
open Polynomial
open scoped BigOperators
noncomputable section
/-- A coefficientwise lower bound on a polynomial over a finite positive
interval. Positive coefficients use the left endpoint, negative ones
the right. A shifted polynomial can use the same certificate locally. -/
def xingIntervalPolyLower (P:Polynomial ℚ) (a b:ℚ) (N:ℕ):ℚ :=
  ∑ i∈Finset.range N, if 0≤P.coeff i then P.coeff i*a^i else P.coeff i*b^i
theorem xing_interval_poly_lower (P:Polynomial ℚ) (a b L:ℚ) (N:ℕ)
    (ha:0≤a) (hL:a≤L) (hb:L≤b) (hdeg:P.natDegree<N):
    xingIntervalPolyLower P a b N≤P.eval L:=by
  unfold xingIntervalPolyLower
  rw [Polynomial.eval_eq_sum_range' hdeg L]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hL _) hc
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (ha.trans hL) hb _) (le_of_lt (lt_of_not_ge hc))
theorem xing_interval_poly_positive (P:Polynomial ℚ) (B W L:ℚ) (N:ℕ)
    (hL:B≤L) (hW:L≤B+W)
    (hdeg:(P.comp (X+C B)).natDegree<N)
    (hpos:0<xingIntervalPolyLower (P.comp (X+C B)) 0 W N):
    0<P.eval L:=by
  have h:=xing_interval_poly_lower (P.comp (X+C B)) 0 W (L-B) N (by norm_num) (by linarith) (by linarith) hdeg
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_add_cancel] at h
  exact hpos.trans_le h
theorem xing_packet_interval_sign (S T:Finset ℤ) (B W L:ℚ) (N:ℕ)
    (hL:0<L) (hLB:B≤L) (hW:L≤B+W)
    (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hdeg:((xingPacketWronskian S T).comp (X+C B)).natDegree<N)
    (hpos:0<xingIntervalPolyLower ((xingPacketWronskian S T).comp (X+C B)) 0 W N):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have h:=xing_interval_poly_positive _ B W L N hLB hW hdeg hpos
  rw [xing_packet_wronskian_identity S T L hL hS hT] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive S L hL hS) (xing_shift_product_positive T L hL hT))).mp h)
#print axioms xing_interval_poly_lower
#print axioms xing_interval_poly_positive
#print axioms xing_packet_interval_sign
end
end Erdos287
