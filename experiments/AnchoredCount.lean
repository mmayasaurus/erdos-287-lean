module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- The Fermat indicator yields a direct count of assignments at a
prescribed target (modulo p), retaining the anchor. -/
theorem fermat_anchor_count (p : ℕ) [Fact p.Prime] {α : Type*}
    [DecidableEq α] (S : Finset α) (v : α→ZMod p) (t : ZMod p) :
    (∑ x∈S,(1-(v x-t)^(p-1))) =
      ((S.filter (fun x=>v x=t)).card : ZMod p) := by
  classical
  rw [←sum_boole]
  apply sum_congr rfl
  intro x hx
  by_cases h : v x=t
  · simp [h,(show p-1≠0 by have := (Fact.out : p.Prime).one_lt;omega)]
  · have hn : v x-t≠0 := sub_ne_zero.mpr h
    simp [h,ZMod.pow_card_sub_one_eq_one hn]
/-- Nonzero modular count certifies at least one witness. Zero
modular count alone does not certify impossibility. -/
theorem fermat_anchor_nonzero (p : ℕ) [Fact p.Prime] {α : Type*}
    [DecidableEq α] (S : Finset α) (v : α→ZMod p) (t : ZMod p)
    (h : (∑ x∈S,(1-(v x-t)^(p-1)))≠0) :
    ∃ x∈S,v x=t := by
  classical
  by_contra hn
  have he : S.filter (fun x=>v x=t)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply h
  rw [fermat_anchor_count,he]
  simp
#print axioms fermat_anchor_nonzero
end Erdos287
