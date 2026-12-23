module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- A modularly isolated weight distinguishes any two subsets. This
abstracts the reciprocal sums of primes in a short interval. -/
theorem isolated_weight_injective (P : Finset ℕ) (w : ℕ → ℕ)
    (h : ∀ p ∈ P, ¬ p ∣ w p)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p≠q → p ∣ w q) :
    Set.InjOn (fun S : Finset ℕ => ∑ p ∈ S, w p) (↑P.powerset : Set (Finset ℕ)) := by
  classical
  intro S hS T hT he
  have hs : S⊆P := mem_powerset.mp hS
  have ht : T⊆P := mem_powerset.mp hT
  have single : ∀ (A B : Finset ℕ), A⊆P → B⊆P →
      (∑ p ∈ A, w p) = (∑ p ∈ B, w p) → A⊆B := by
    intro A B ha hb hab p hp
    by_contra hn
    have hpp := ha hp
    have hB : p ∣ ∑ q ∈ B, w q := dvd_sum (fun q hq => hd p hpp q (hb hq) (fun e => hn (e ▸ hq)))
    have hE : p ∣ ∑ q ∈ A.erase p, w q := dvd_sum (fun q hq =>
      hd p hpp q (ha (mem_erase.mp hq).2) (fun e => (mem_erase.mp hq).1 e.symm))
    have hA : p ∣ ∑ q ∈ A, w q := by rw [hab]; exact hB
    rw [← sum_erase_add _ _ hp] at hA
    have hwp : p ∣ w p := (Nat.dvd_add_iff_right hE).mpr hA
    exact h p hpp hwp
  exact Subset.antisymm (single S T hs ht he) (single T S ht hs he.symm)

theorem isolated_weight_many_sums (P : Finset ℕ) (w : ℕ → ℕ)
    (h : ∀ p ∈ P, ¬ p ∣ w p)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p≠q → p ∣ w q) :
    (P.powerset.image (fun S => ∑ p ∈ S, w p)).card = 2^P.card := by
  classical
  rw [card_image_of_injOn (isolated_weight_injective P w h hd), card_powerset]

#print axioms isolated_weight_injective
#print axioms isolated_weight_many_sums
end Erdos287
