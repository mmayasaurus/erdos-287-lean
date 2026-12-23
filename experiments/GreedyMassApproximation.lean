module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- Bounded nonnegative weights admit a subset approaching a target from below.
If the available mass reaches the target, the error is less than the bound
on one weight (with a weak inequality at equality). -/
theorem greedy_mass_approximation (A : Finset ℕ) (w : ℕ→ℕ) (e : ℕ)
    (hw : ∀ a∈A,w a≤e) :
    ∀ t : ℕ, t≤∑ a∈A,w a →
      ∃ S⊆A, (∑ a∈S,w a)≤t ∧ t≤(∑ a∈S,w a)+e := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro t ht
    simp at ht
    exact ⟨∅,by simp,by simp [ht],by simp [ht]⟩
  | @insert a A ha ih =>
    intro t ht
    rw [sum_insert ha] at ht
    have hwa := hw a (mem_insert_self _ _)
    have hwA : ∀ b∈A,w b≤e := fun b hb=>hw b (mem_insert_of_mem hb)
    by_cases h : t≤∑ b∈A,w b
    · obtain ⟨S,hS,hs,he⟩ := ih hwA t h
      exact ⟨S,hS.trans (subset_insert _ _),hs,he⟩
    · exact ⟨A,subset_insert _ _,by omega,by omega⟩
#print axioms greedy_mass_approximation
end Erdos287
