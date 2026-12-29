import ReciprocalPairDivisorParam
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287

/-- For a fixed increment 1/K, there are at most τ(K²) distinct
pairs, even before requiring parity, protection or bounded interval. -/
theorem equal_increment_divisor_count (K:ℕ) (hK:0 < K) (E:Finset (ℕ×ℕ))
    (hE:∀ z∈E,0 < z.1 ∧ 0 < z.2 ∧ (1:ℚ)/z.1-1/z.2=1/K) :
    E.card  ≤  (K^2).divisors.card := by
  classical
  let f := fun z : ℕ×ℕ => K-z.1
  have hfact : ∀ z∈E,z.1 < K ∧ z.1 < z.2 ∧ (K-z.1)*(K+z.2)=K^2 := by
    intro z hz
    exact reciprocal_pair_factor K z.1 z.2 hK (hE z hz).1 (hE z hz).2.1 (hE z hz).2.2
  have hinj : Set.InjOn f E := by
    intro x hx y hy he
    have h1:=hfact x hx
    have h2:=hfact y hy
    dsimp [f] at he
    have hx' : x.1=y.1 := by omega
    have hp : 0 < K-x.1 := by omega
    have hmul : (K-x.1)*(K+x.2)=(K-x.1)*(K+y.2) := by rw [h1.2.2,hx',h2.2.2]
    have hy' : x.2=y.2 := by
      have hh:=Nat.eq_of_mul_eq_mul_left hp hmul
      omega
    exact Prod.ext hx' hy'
  have hsub : E.image f ⊆ (K^2).divisors := by
    intro d hd
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨K+z.2,(hfact z hz).2.2.symm⟩,pow_ne_zero _ hK.ne'⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Quantitative limitation of the equal-increment route:
the maximum count is subpower in K, via the elementary
divisor-power bound; repeating a common step cannot by itself
give a macroscopic correction interval at comparable scale. -/
theorem equal_increment_count_power (K k:ℕ) (hK:0 < K) (hk:0 < k) (E:Finset (ℕ×ℕ))
    (hE:∀ z∈E,0 < z.1 ∧ 0 < z.2 ∧ (1:ℚ)/z.1-1/z.2=1/K) :
    E.card^k ≤ (k+1)^(k*2^k)*K^2 := by
  exact (Nat.pow_le_pow_left (equal_increment_divisor_count K hK E hE) k).trans
    (divisor_power_budget (K^2) k (by positivity) hk)

#print axioms equal_increment_divisor_count
#print axioms equal_increment_count_power
end Erdos287
