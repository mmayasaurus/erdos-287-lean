import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace Erdos287
/-- A checked modular digit correction for the cleared numerator.
    If both numerator and removal have the specified p-adic scale
    and agree on their next digit, the difference has one more p
    factor. This is stated over integers to avoid truncated subtraction. -/
theorem clear_next_prime_digit (p d:ℕ) (N C x y:ℤ)
    (hN:N=(p:ℤ)^d*x) (hC:C=(p:ℤ)^d*y)
    (hmod:(p:ℤ)∣x-y) :
    (p:ℤ)^(d+1)∣N-C := by
  obtain ⟨z,hz⟩ := hmod
  refine ⟨z,?_⟩
  rw [hN,hC,pow_succ,←mul_sub_left_distrib,hz]
  ring

/-- Removing a contribution divisible by every previously cleared
    full prime power preserves the existing tests. -/
theorem preserve_other_digits {I:Type*} (S:Finset I)
    (D:I→ℤ) (N C:ℤ) (hN:∀ i∈S,D i∣N)
    (hC:∀ i∈S,D i∣C) : ∀ i∈S,D i∣N-C :=
  fun i hi=>dvd_sub (hN i hi) (hC i hi)

/-- A coprime cofactor c with prescribed cleared-digit inverse
    supplies the required next residue. -/
theorem cofactor_digit_agrees (p:ℕ) [NeZero p] (t z c:ℕ)
    (hc:c.Coprime p)
    (hres:(c:ZMod p)*(t:ZMod p)=z) :
    (z:ZMod p)*(c:ZMod p)⁻¹=t := by
  rw [←hres]
  calc
    _=(t:ZMod p)*((c:ZMod p)*(c:ZMod p)⁻¹) := by ring
    _=_ := by rw [ZMod.coe_mul_inv_eq_one c hc,mul_one]

#print axioms clear_next_prime_digit
#print axioms preserve_other_digits
#print axioms cofactor_digit_agrees
end Erdos287
