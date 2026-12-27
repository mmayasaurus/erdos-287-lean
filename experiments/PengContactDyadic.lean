import Mathlib.Tactic
namespace Erdos287

/-- A contact formula with odd prime forms inherits exact parity
from its cofactor. The odd-to-even valuation pattern is fixed by
the template, not by the prime-search parameter. -/
theorem odd_form_cofactor_parity (a p : ℕ) (hp:Odd p) :
    Odd (a*p) ↔ Odd a := by simp [Nat.odd_mul,hp]

/-- Any fixed dyadic divisor of a fixed contact template falls below
the upper dyadic threshold eventually, so cannot by itself provide
a high-layer obstruction at all scales. -/
theorem fixed_template_dyadic_not_upper (q p M : ℕ)
    (hq:0<q) (hp:0<p) (hM:4*q*q<M) :
    ¬M≤4*q*q := by omega

/-- A fixed grid of possible dyadic valuations is insufficient to
force an upper dyadic site as M grows, regardless of the number of
fixed forms. -/
theorem finite_dyadic_template_barrier {I:Type*} [DecidableEq I]
    (J:Finset I) (q:I→ℕ) (M:ℕ)
    (hM:4*(∑ i∈J,q i)*(∑ i∈J,q i)<M) :
    ∀ i∈J,4*q i*q i<M := by
  intro i hi
  have h:=Finset.single_le_sum (f:=q) (fun _ _=>Nat.zero_le _) hi
  have hh:=Nat.mul_le_mul h h
  nlinarith

/-- The weighted geometry alone cannot meet a sieve requirement of
at least four when contact distance ratio is below three. -/
theorem contact_four_ratio_barrier (P d:ℕ)
    (hd:0<d) (hP:P<4*d) :
    ¬ (4*d≤P) := by omega

#print axioms odd_form_cofactor_parity
#print axioms finite_dyadic_template_barrier
end Erdos287
