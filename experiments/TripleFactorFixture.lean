import ActualTripleFactor
open Classical
open scoped BigOperators
namespace Erdos287
/-- Actual three-carrier cancellation with nonzero quotient is
possible: p=17, positive cofactors 1,2,5 yield 1/10. -/
theorem triple_nonzero_quotient_fixture:
    signedGridMass ({17,34,85}:Finset ℕ) (fun _=>true)=1/10 ∧
    (1+5:ℤ)*(2+5)=5^2+17∧
    (signedGridMass ({17,34,85}:Finset ℕ) (fun _=>true)).den∣10:=by decide +kernel

/-- At high primes the exact factor case still admits nontrivial
mixed changes: 1/(2p)=1/(3p)+1/(6p). -/
theorem triple_exact_cancellation_fixture (p:ℕ) (hp:0<p):
    (1:ℚ)/(2*p:ℕ)=(1:ℚ)/(3*p:ℕ)+(1:ℚ)/(6*p:ℕ):=by
  push_cast
  have h:(p:ℚ)≠0:=by exact_mod_cast hp.ne'
  field_simp <;> ring

/-- Divisor factorization, not just a boolean pass, enumerates
all exact signed companions of a particular signed carrier 6. -/
def tripleSixPartners : Finset (ℤ×ℤ):=
  ((Finset.Icc (-12:ℤ) 12).product (Finset.Icc (-12:ℤ) 12)).filter
    (fun xy=>xy.1≠0∧xy.2≠0∧xy.1.natAbs≠xy.2.natAbs∧xy.1.natAbs≠6∧xy.2.natAbs≠6∧
      (xy.1+6)*(xy.2+6)=36)

theorem triple_six_partner_bound:tripleSixPartners.card≤2*(36:ℕ).divisors.card:=by
  exact triple_partner_card_bound tripleSixPartners 36 6 (by decide) (fun xy h=>(Finset.mem_filter.mp h).2.2.2.2.2.2)
#print axioms triple_nonzero_quotient_fixture
#print axioms triple_exact_cancellation_fixture
#print axioms triple_six_partner_bound
end Erdos287
