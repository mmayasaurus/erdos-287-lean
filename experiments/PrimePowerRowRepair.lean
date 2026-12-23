module
public import DisjointRowRepair
@[expose] public section
namespace Erdos287
open Finset

/-- Distinct bases yield coprime prime powers, so large powered rows
are also disjoint, even if the underlying primes are small. -/
theorem large_power_rows_disjoint (U : Finset ℕ) (M p q e f : ℕ)
    (hpos : ∀ a ∈ U, 0 < a) (hU : ∀ a ∈ U, a ≤ M)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hprod : M < p^e*q^f) :
    Disjoint (U.filter (fun a => p^e ∣ a)) (U.filter (fun a => q^f ∣ a)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨hau, hap⟩ := mem_filter.mp ha
  obtain ⟨_, haq⟩ := mem_filter.mp hb
  have hdiv : p^e*q^f ∣ a :=
    (Nat.coprime_pow_primes e f hp hq hne).mul_dvd_of_dvd_of_dvd hap haq
  exact (not_lt_of_ge ((Nat.le_of_dvd (hpos a hau) hdiv).trans (hU a hau))) hprod

theorem simultaneous_power_repair (M : ℕ) (U B I : Finset ℕ)
    (e : ℕ → ℕ) (R : ℕ → Finset ℕ) (P : ℕ → Finset ℕ → Prop)
    (hpos : ∀ a ∈ U, 0 < a) (hU : ∀ a ∈ U, a ≤ M)
    (hp : ∀ p ∈ I, Nat.Prime p)
    (hprod : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → M < p^(e p)*q^(e q))
    (hrow : ∀ p ∈ I, R p ⊆ U.filter (fun a => p^(e p) ∣ a))
    (hgap : ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∨ b ∈ B)
    (havail : ∀ i ∈ I, ∃ S : Finset ℕ, S ⊆ R i ∧ P i S) :
    ∃ S : Finset ℕ, S ⊆ I.biUnion R ∧ (∀ i ∈ I, P i (S ∩ R i)) ∧
      ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∪ S ∨ b ∈ B ∪ S := by
  have hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j) := by
    intro i hi j hj hne
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      Finset.disjoint_left.mp (large_power_rows_disjoint U M i j (e i) (e j) hpos hU
        (hp i hi) (hp j hj) hne (hprod i hi j hj hne))
        (hrow i hi hxi) (hrow j hj hxj))
  obtain ⟨S,hS,hP⟩ := disjoint_row_repair I R P hd havail
  exact ⟨S,hS,hP,backbone_no_adjacent_omissions U B S hgap⟩

#print axioms large_power_rows_disjoint
#print axioms simultaneous_power_repair
end Erdos287
