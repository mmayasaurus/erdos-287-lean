import XingPolynomialSignCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- One negative low-degree block and one positive high-degree block.
Once positive at L0, the polynomial keeps its positive sign at every
L≥L0: rescale both blocks by the same pivot power. -/
theorem xing_polynomial_one_turn_positive (P:Polynomial ℚ) (L0 L:ℚ) (d N:ℕ)
    (hL0:0<L0) (hL:L0≤L) (hdeg:P.natDegree<N)
    (hd:d≤N)
    (hlo:∀ i<d,P.coeff i≤0) (hhi:∀ i≥d,0≤P.coeff i)
    (h0:0<P.eval L0):
    0<P.eval L:=by
  let t:=L/L0
  have ht:1≤t:=(le_div_iff₀ hL0).mpr (by simpa using hL)
  have ht0:0<t:=by linarith
  have he:L=L0*t:=by dsimp [t];field_simp
  have hpoint:∀ i∈Finset.range N,P.coeff i*L0^i*t^d≤P.coeff i*L^i:=by
    intro i hi
    have hco:0≤L0^i:=pow_nonneg hL0.le _
    rw [he,mul_pow]
    by_cases h:i<d
    · have hpow:t^i≤t^d:=pow_le_pow_right₀ ht h.le
      rw [←mul_assoc]
      exact mul_le_mul_of_nonpos_left hpow (mul_nonpos_of_nonpos_of_nonneg (hlo i h) hco)
    · have hpow:t^d≤t^i:=pow_le_pow_right₀ ht (by omega)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (hhi i (by omega)) hco)
  have hs:=Finset.sum_le_sum hpoint
  rw [←Finset.sum_mul,←Polynomial.eval_eq_sum_range' hdeg L0,←Polynomial.eval_eq_sum_range' hdeg L] at hs
  exact (mul_pos h0 (pow_pos ht0 _)).trans_le hs
#print axioms xing_polynomial_one_turn_positive
end
end Erdos287
