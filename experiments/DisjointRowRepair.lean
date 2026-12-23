module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287
open Finset

/-- A family of disjoint rows admits simultaneous repairs. Each local repair
may have its own target and predicates, with no cross-row interference. -/
theorem disjoint_row_repair {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (R : ι → Finset α)
    (P : ι → Finset α → Prop)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j))
    (havail : ∀ i ∈ I, ∃ S : Finset α, S ⊆ R i ∧ P i S) :
    ∃ S : Finset α, S ⊆ I.biUnion R ∧ ∀ i ∈ I, P i (S ∩ R i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert i I hni ih =>
    have hi : i ∈ insert i I := mem_insert_self _ _
    obtain ⟨A, hA, hPA⟩ := havail i hi
    obtain ⟨B, hB, hPB⟩ := ih (fun j hj k hk hne => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
      (fun j hj => havail j (mem_insert_of_mem hj))
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_biUnion.mpr ⟨i, hi, hA hx⟩
      · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp (hB hx)
        exact mem_biUnion.mpr ⟨j, mem_insert_of_mem hj, hxj⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj'
      · have he : (A ∪ B) ∩ R j = A := by
          ext x
          constructor
          · intro hx
            obtain ⟨h, hxi⟩ := mem_inter.mp hx
            rcases mem_union.mp h with h|h
            · exact h
            · obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp (hB h)
              have hne : j ≠ k := by intro e; subst k; exact hni hk
              exact False.elim (Finset.disjoint_left.mp (hd j hi k (mem_insert_of_mem hk) hne) hxi hxk)
          · intro hx
            exact mem_inter.mpr ⟨mem_union_left _ hx, hA hx⟩
        rw [he]
        exact hPA
      · have hne : i ≠ j := by intro e; subst j; exact hni hj'
        have he : (A ∪ B) ∩ R j = B ∩ R j := by
          ext x
          constructor
          · intro hx
            obtain ⟨h, hxj⟩ := mem_inter.mp hx
            rcases mem_union.mp h with h|h
            · exact False.elim (Finset.disjoint_left.mp (hd i hi j hj hne) (hA h) hxj)
            · exact mem_inter.mpr ⟨h, hxj⟩
          · intro hx
            exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
        rw [he]
        exact hPB j hj'

/-- Adding sites to an odd backbone cannot create two successive omissions. -/
theorem backbone_no_adjacent_omissions (U B S : Finset ℕ)
    (h : ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∨ b ∈ B) :
    ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∪ S ∨ b ∈ B ∪ S := by
  intro a ha b hb hab
  rcases h a ha b hb hab with h|h
  · exact Or.inl (mem_union_left _ h)
  · exact Or.inr (mem_union_left _ h)

/-- Distinct prime rows are disjoint whenever both primes are above the
square-root scale. -/
theorem large_prime_rows_disjoint (U : Finset ℕ) (M p q : ℕ)
    (hpos : ∀ a ∈ U, 0 < a) (hU : ∀ a ∈ U, a ≤ M)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hprod : M < p*q) :
    Disjoint (U.filter (fun a => p ∣ a)) (U.filter (fun a => q ∣ a)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨hau, hap⟩ := mem_filter.mp ha
  obtain ⟨_, haq⟩ := mem_filter.mp hb
  have hdiv : p*q ∣ a := Nat.Prime.dvd_mul_of_dvd_ne hne hp hq hap haq
  exact (not_lt_of_ge ((Nat.le_of_dvd (hpos a hau) hdiv).trans (hU a hau))) hprod

/-- Independent medium-prime repairs can be combined into one selection
while preserving the gap constraint, assuming each reserve row is solvable. -/
theorem simultaneous_prime_repair (M : ℕ) (U B I : Finset ℕ)
    (R : ℕ → Finset ℕ) (P : ℕ → Finset ℕ → Prop)
    (hpos : ∀ a ∈ U, 0 < a) (hU : ∀ a ∈ U, a ≤ M)
    (hp : ∀ p ∈ I, Nat.Prime p)
    (hprod : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → M < p*q)
    (hrow : ∀ p ∈ I, R p ⊆ U.filter (fun a => p ∣ a))
    (hgap : ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∨ b ∈ B)
    (havail : ∀ i ∈ I, ∃ S : Finset ℕ, S ⊆ R i ∧ P i S) :
    ∃ S : Finset ℕ, S ⊆ I.biUnion R ∧ (∀ i ∈ I, P i (S ∩ R i)) ∧
      ∀ a ∈ U, ∀ b ∈ U, a+1=b → a ∈ B ∪ S ∨ b ∈ B ∪ S := by
  have hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j) := by
    intro i hi j hj hne
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      Finset.disjoint_left.mp (large_prime_rows_disjoint U M i j hpos hU
        (hp i hi) (hp j hj) hne (hprod i hi j hj hne))
        (hrow i hi hxi) (hrow j hj hxj))
  obtain ⟨S,hS,hP⟩ := disjoint_row_repair I R P hd havail
  exact ⟨S,hS,hP,backbone_no_adjacent_omissions U B S hgap⟩

#print axioms simultaneous_prime_repair
#print axioms large_prime_rows_disjoint
#print axioms disjoint_row_repair
#print axioms backbone_no_adjacent_omissions
end Erdos287
