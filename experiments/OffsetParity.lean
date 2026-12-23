module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- In any finite set, a fixed-point-free involution decomposes
the set into pairs. -/
theorem fixedfree_involution_even {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α→α)
    (hmem : ∀ x∈S,f x∈S) (hinv : ∀ x∈S,f (f x)=x)
    (hneq : ∀ x∈S,f x≠x) : 2∣S.card := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S=∅
  · simp [he]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  let T := (S.erase x).erase (f x)
  have hne := hneq x hx
  have hfx := hmem x hx
  have hfx' : f x∈S.erase x := mem_erase.mpr ⟨hne,hfx⟩
  have hsub : T⊆S := (erase_subset _ _).trans (erase_subset _ _)
  have hcard : T.card=S.card-2 := by
    dsimp [T]
    rw [card_erase_of_mem hfx',card_erase_of_mem hx]
    omega
  have hlt : T.card<S.card := by
    have h := card_pos.mpr ⟨x,hx⟩
    omega
  have hss : T⊂S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro e; rw [e] at hlt; omega
  have hT : ∀ y∈T,f y∈T := by
    intro y hy
    have hyS := hsub hy
    have h1 := mem_erase.mp hy
    have h2 := mem_erase.mp h1.2
    apply mem_erase.mpr
    refine ⟨?_,mem_erase.mpr ⟨?_,hmem y hyS⟩⟩
    · intro e
      have eq := congrArg f e
      rw [hinv y hyS,hinv x hx] at eq
      exact h2.1 eq
    · intro e
      have eq := congrArg f e
      rw [hinv y hyS] at eq
      exact h1.1 eq
  have hh := ih T hss hT (fun y hy=>hinv y (hsub hy)) (fun y hy=>hneq y (hsub hy))
  have h2 : 2≤S.card := by
    have hh' : ({x,f x}:Finset α)⊆S := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
    have hc := card_le_card hh'
    simpa [hne.symm] using hc
  omega
#print axioms fixedfree_involution_even
end Erdos287
