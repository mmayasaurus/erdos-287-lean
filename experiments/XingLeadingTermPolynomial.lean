import XingPolynomialSignCertificate
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- An explicit leading-term dominance certificate uses only the actual
sum of absolute lower coefficients, not a generic interval width bound. -/
theorem xing_polynomial_leading_tail (P:Polynomial ℚ) (L B:ℚ) (d:ℕ)
    (hL:1≤L) (hdeg:P.natDegree≤d) (hcoef:0<P.coeff d)
    (hB:(∑ i∈Finset.range d,|P.coeff i|)≤B)
    (hgate:B<P.coeff d*L) :
    0<P.eval L:=by
  have hL0:0<L:=by linarith
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree<d+1 by omega) L,Finset.sum_range_succ]
  cases d with
  | zero =>
    simp_all
  | succ d =>
    have htail: -(B*L^d)≤∑ i∈Finset.range (d+1),P.coeff i*L^i:=by
      have h1:∑ i∈Finset.range (d+1),|P.coeff i| *L^i≤B*L^d:=by
        calc
          _≤∑ i∈Finset.range (d+1),|P.coeff i| *L^d:=by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by have :=Finset.mem_range.mp hi;omega)) (abs_nonneg _)
          _=(∑ i∈Finset.range (d+1),|P.coeff i|)*L^d:=by rw [Finset.sum_mul]
          _≤_:=mul_le_mul_of_nonneg_right hB (pow_nonneg hL0.le _)
      have h2:∑ i∈Finset.range (d+1),-(|P.coeff i| *L^i)≤∑ i∈Finset.range (d+1),P.coeff i*L^i:=by
        apply Finset.sum_le_sum
        intro i hi
        rw [←neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hL0.le _)
      rw [Finset.sum_neg_distrib] at h2
      linarith
    have hg:=mul_lt_mul_of_pos_right hgate (pow_pos hL0 d)
    rw [mul_assoc,←pow_succ'] at hg
    linarith
#print axioms xing_polynomial_leading_tail
end
end Erdos287
