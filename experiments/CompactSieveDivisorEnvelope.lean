import DivisorPowerBudget
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def divisorEnvelopeConstant (r:ℕ):ℕ := (r+1)^(r*2^r)

/-- Counting every coefficient tuple by the corresponding divisors
gives a pointwise bound for the square of a bounded-coefficient sum.
This is independent of the particular sieve coefficients. -/
theorem sieve_weight_envelope {I:Type*} [DecidableEq I]
    (J:Finset I) (v:I→ℝ) (h:∀ j∈J,|v j|≤1):
    (∑ j∈J,v j)^2≤(J.card:ℝ)^2 := by
  have h1 : |∑ j∈J,v j|≤∑ j∈J,|v j|:=Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ j∈J,|v j|)≤J.card:=by
    calc
      _≤∑ _j∈J,(1:ℝ):=Finset.sum_le_sum h
      _=_:=by simp
  have h3:=h1.trans h2
  have h4:=abs_nonneg (∑ j∈J,v j)
  rw [←sq_abs]
  exact pow_le_pow_left₀ h4 h3 _

/-- Existing elementary divisor-power estimate, combined over any
fixed number of positive forms. The resulting exponent can be
made arbitrarily small by choosing a larger r. -/
theorem sieve_divisor_tuple_power {I:Type*} [DecidableEq I]
    (J:Finset I) (T:I→ℕ) (X r:ℕ) (hr:0<r)
    (hT:∀ j∈J,0<T j∧T j≤X):
    (∏ j∈J,(T j).divisors.card)^r≤
      (divisorEnvelopeConstant r*X)^J.card := by
  rw [← Finset.prod_pow]
  calc
    _≤∏ j∈J,divisorEnvelopeConstant r*X:=by
      apply Finset.prod_le_prod'
      intro j hj
      exact (Erdos287.divisor_power_budget (T j) r (hT j hj).1 hr).trans
        (Nat.mul_le_mul_left _ (hT j hj).2)
    _=_:=by simp

/-- A uniform integer root budget converts the tuple-power
bound back to the divisor-tuple count. -/
theorem sieve_divisor_tuple_count {I:Type*} [DecidableEq I]
    (J:Finset I) (T:I→ℕ) (X r B:ℕ) (hr:0<r)
    (hT:∀ j∈J,0<T j∧T j≤X)
    (hB:(divisorEnvelopeConstant r*X)^J.card≤B^r):
    (∏ j∈J,(T j).divisors.card)≤B := by
  exact (Nat.pow_le_pow_iff_left hr.ne').mp
    ((sieve_divisor_tuple_power J T X r hr hT).trans hB)

/-- Direct bound when the sieve coefficient sum has at most as
many terms as the complete Cartesian product of divisor pools. -/
theorem bounded_sieve_weight {I J:Type*} [DecidableEq I] [DecidableEq J]
    (F:Finset I) (T:I→ℕ) (C:Finset J) (w:J→ℝ) (X r B:ℕ)
    (hr:0<r) (hT:∀ i∈F,0<T i∧T i≤X)
    (hB:(divisorEnvelopeConstant r*X)^F.card≤B^r)
    (hC:C.card≤∏ i∈F,(T i).divisors.card) (hw:∀ j∈C,|w j|≤1):
    (∑ j∈C,w j)^2≤(B:ℝ)^2 := by
  have hc:=hC.trans (sieve_divisor_tuple_count F T X r B hr hT hB)
  have hc':(C.card:ℝ)≤B:=by exact_mod_cast hc
  exact (sieve_weight_envelope C w hw).trans (pow_le_pow_left₀ (by positivity) hc' _)

#print axioms sieve_weight_envelope
#print axioms sieve_divisor_tuple_power
#print axioms bounded_sieve_weight
end Erdos287.CompactPole
namespace Erdos287.CompactPole
open scoped BigOperators
/-- For any fixed number k of linear forms and any integer t>0,
choose r=2kt. The squared divisor-tuple count raised to t is
at most a fixed coefficient times X. This is an exact
integer form of a uniform subpower sieve-weight envelope. -/
theorem sieve_divisor_subpower {I:Type*} [DecidableEq I]
    (J:Finset I) (T:I→ℕ) (X t:ℕ) (ht:0<t)
    (hJ:0<J.card) (hT:∀ j∈J,0<T j∧T j≤X):
    ((∏ j∈J,(T j).divisors.card)^2)^t≤
      divisorEnvelopeConstant (2*J.card*t)*X := by
  let k:=J.card
  let r:=2*k*t
  have hr:0<r:=by dsimp [r,k];positivity
  have h:=sieve_divisor_tuple_power J T X r hr hT
  have hpow:(((∏ j∈J,(T j).divisors.card)^2)^t)^k≤
      (divisorEnvelopeConstant r*X)^k:=by
    rw [←pow_mul,←pow_mul]
    have he:2*(t*k)=r:=by dsimp [r];ring
    rw [he]
    exact h
  exact (Nat.pow_le_pow_iff_left hJ.ne').mp hpow
#print axioms sieve_divisor_subpower
end Erdos287.CompactPole
