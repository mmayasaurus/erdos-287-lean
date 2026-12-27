import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Powersmoothness needs a buffer before multiplying by a small
prime. Ordinary smoothness of the prime support is insufficient. -/
def boundedPrimePowers (n B:ℕ):Prop :=
  ∀ p:ℕ,p.Prime→p^(n.factorization p)≤B

theorem bounded_prime_powers_mul (s l B L:ℕ)
    (hs0:s≠0) (hl0:l≠0) (hs:boundedPrimePowers s B)
    (hl:boundedPrimePowers l L):
    boundedPrimePowers (s*l) (B*L) := by
  intro p hp
  rw [Nat.factorization_mul hs0 hl0,Finsupp.add_apply,pow_add]
  exact Nat.mul_le_mul (hs p hp) (hl p hp)

theorem small_factor_power_bound (l L:ℕ) (hl:0<l) (hL:l≤L):
    boundedPrimePowers l L := by
  intro p hp
  exact (Nat.le_of_dvd hl ((hp.pow_dvd_iff_le_factorization hl.ne').2 le_rfl)).trans hL

/-- After multiplying the buffered smooth multiplier by a small
factor, no cofactor power reaches the current high layer. -/
theorem protected_multiplier_below_layer (s l B L q:ℕ)
    (hs0:0<s) (hl0:0<l) (hs:boundedPrimePowers s B)
    (hl:l≤L) (hgap:B*L<q):
    ∀ p:ℕ,p.Prime→p^((s*l).factorization p)<q := by
  intro p hp
  exact ((bounded_prime_powers_mul s l B L hs0.ne' hl0.ne' hs
    (small_factor_power_bound l L hl0 hl)) p hp).trans_lt hgap

#print axioms bounded_prime_powers_mul
#print axioms protected_multiplier_below_layer
end Erdos287
