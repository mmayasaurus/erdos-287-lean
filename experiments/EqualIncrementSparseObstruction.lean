import EqualIncrementCountBarrier
import Mathlib.Analysis.SpecificLimits.Normed
open Filter
open scoped Topology
namespace Erdos287

/-- The aggregate mass in a same-step family is eventually less
than any prescribed fixed positive proportion of one, uniformly
over every collection of pairs with increment 1/K. -/
theorem equal_increment_mass_vanishes (m:ℕ) (hm:0 < m) :
    ∀ᶠ K:ℕ in atTop, ∀ E:Finset (ℕ×ℕ),
      (∀ z∈E,0 < z.1 ∧ 0 < z.2 ∧ (1:ℚ)/z.1-1/z.2=1/K) →
      m*E.card < K := by
  filter_upwards [eventually_ge_atTop (m^3*(3+1)^(3*2^3)+1)] with K hK
  intro E hE
  have hpos:0 < K := by omega
  have hbound:=equal_increment_count_power K 3 hpos (by decide) E hE
  by_contra! hc
  have hpow : K^3  ≤  (m*E.card)^3 := Nat.pow_le_pow_left hc 3
  rw [mul_pow] at hpow
  have hupper : K^3  ≤  (m^3*(3+1)^(3*2^3))*K^2 := by
    exact hpow.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (m^3) hbound)
  have hlt : (m^3*(3+1)^(3*2^3))*K^2 < K*K^2 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hk : K*K^2=K^3 := by ring
  rw [hk] at hlt
  exact (not_lt_of_ge hupper) hlt

#print axioms equal_increment_mass_vanishes
end Erdos287
