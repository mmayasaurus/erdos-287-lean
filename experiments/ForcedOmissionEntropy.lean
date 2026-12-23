module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
open Finset
open scoped Classical
/-- Omissions are independent in the graph of adjacent integers. -/
def GapIndependent (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b
noncomputable def gapChoices (U : Finset ℕ) : Finset (Finset ℕ) :=
  by classical exact U.powerset.filter GapIndependent

theorem mem_gapChoices {S U : Finset ℕ} :
    S ∈ gapChoices U ↔ S ⊆ U ∧ GapIndependent S := by
  classical
  simp [gapChoices]

/-- Deleting a collection of vertices loses at most one bit per vertex. -/
theorem gapChoices_delete_bound (U B : Finset ℕ) :
    (gapChoices U).card ≤ (gapChoices (U \ B)).card * 2 ^ B.card := by
  classical
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn (fun S : Finset ℕ => (S \ B, S ∩ B))
  · intro S hS
    have h := mem_gapChoices.mp hS
    apply mem_product.mpr
    refine ⟨mem_gapChoices.mpr ⟨?_, ?_⟩, mem_powerset.mpr inter_subset_right⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · intro a ha b hb
      exact h.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  · intro S _ T _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    ext x
    by_cases hx : x ∈ B
    · have e := congrArg (fun X : Finset ℕ => x ∈ X) h₂
      simpa [hx] using e
    · have e := congrArg (fun X : Finset ℕ => x ∈ X) h₁
      simpa [hx] using e

/-- Force an independent set F of omissions, removing its neighborhood B.
    All free independent choices can be extended by F. -/
theorem gapChoices_forced_lower (U B F : Finset ℕ)
    (hF : F ⊆ U) (hFB : F ⊆ B) (hi : GapIndependent F)
    (hN : ∀ a ∈ F, ∀ b ∈ U, (a + 1 = b ∨ b + 1 = a) → b ∈ B) :
    (gapChoices (U \ B)).card ≤
      ((gapChoices U).filter (fun S => F ⊆ S)).card := by
  classical
  apply card_le_card_of_injOn (fun S : Finset ℕ => S ∪ F)
  · intro S hS
    have h := mem_gapChoices.mp hS
    apply mem_filter.mpr
    refine ⟨mem_gapChoices.mpr ⟨?_, ?_⟩, subset_union_right⟩
    · exact union_subset (fun _ hx => (mem_sdiff.mp (h.1 hx)).1) hF
    · intro a ha b hb hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact h.2 a ha b hb hab
      · exact (mem_sdiff.mp (h.1 ha)).2 (hN b hb a (mem_sdiff.mp (h.1 ha)).1 (Or.inr hab))
      · exact (mem_sdiff.mp (h.1 hb)).2 (hN a ha b (mem_sdiff.mp (h.1 hb)).1 (Or.inl hab))
      · exact hi a ha b hb hab
  · intro S hS T hT heq
    change S ∪ F = T ∪ F at heq
    have hs := (mem_gapChoices.mp hS).1
    have ht := (mem_gapChoices.mp hT).1
    ext x
    constructor
    · intro hx
      have hxF : x ∉ F := fun hf => (mem_sdiff.mp (hs hx)).2 (hFB hf)
      have hxu : x ∈ S ∪ F := mem_union.mpr (Or.inl hx)
      rw [heq] at hxu
      exact (mem_union.mp hxu).resolve_right hxF
    · intro hx
      have hxF : x ∉ F := fun hf => (mem_sdiff.mp (ht hx)).2 (hFB hf)
      have hxu : x ∈ T ∪ F := mem_union.mpr (Or.inl hx)
      rw [← heq] at hxu
      exact (mem_union.mp hxu).resolve_right hxF

theorem gapChoices_forced_factor (U B F : Finset ℕ)
    (hF : F ⊆ U) (hFB : F ⊆ B) (hi : GapIndependent F)
    (hN : ∀ a ∈ F, ∀ b ∈ U, (a + 1 = b ∨ b + 1 = a) → b ∈ B) :
    (gapChoices U).card ≤ ((gapChoices U).filter (fun S => F ⊆ S)).card * 2 ^ B.card :=
  (gapChoices_delete_bound U B).trans
    (Nat.mul_le_mul_right _ (gapChoices_forced_lower U B F hF hFB hi hN))

/-- Each forced omission prescribes at most three sites. -/
theorem gapChoices_force_at_most_three_bits (U F : Finset ℕ)
    (hF : F ⊆ U) (hi : GapIndependent F) :
    (gapChoices U).card ≤ ((gapChoices U).filter (fun S => F ⊆ S)).card *
      2 ^ (3 * F.card) := by
  classical
  let B := F ∪ F.image (fun n => n+1) ∪ F.image (fun n => n-1)
  have hFB : F ⊆ B := by
    intro n hn
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hn)))
  have hN : ∀ a ∈ F, ∀ b ∈ U, (a + 1 = b ∨ b + 1 = a) → b ∈ B := by
    intro a ha b _ h
    rcases h with h|h
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨a, ha, h⟩))))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a, ha, by omega⟩))
  have hB : B.card ≤ 3 * F.card := by
    calc
      B.card ≤ (F ∪ F.image (fun n => n+1)).card + (F.image (fun n => n-1)).card :=
        card_union_le _ _
      _ ≤ (F.card + (F.image (fun n => n+1)).card) + (F.image (fun n => n-1)).card :=
        Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (F.card + F.card) + F.card :=
        Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
      _ = 3 * F.card := by omega
  exact (gapChoices_forced_factor U B F hF hFB hi hN).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hB))

#print axioms gapChoices_force_at_most_three_bits
#print axioms gapChoices_delete_bound
#print axioms gapChoices_forced_factor
end Erdos287
