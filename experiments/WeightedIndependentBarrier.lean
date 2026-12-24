module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- A weighted first-moment sieve witness forces an edge only if all
independent hit sets lie below the same threshold. -/
theorem weighted_hit_edge (I : Finset Nat) (E : Nat→Nat→Prop)
    (w : Nat→Nat) (B : Nat)
    (hcap : ∀ S⊆I,(∀ i∈S,∀ j∈S,i≠j→¬E i j) → (∑ i∈S,w i)≤B)
    (S : Finset Nat) (hS : S⊆I) (hlarge : B<∑ i∈S,w i) :
    ∃ i∈S,∃ j∈S,i≠j ∧ E i j := by
  by_contra h
  push_neg at h
  exact (Nat.not_le_of_gt hlarge) (hcap S hS h)
/-- A cover by independent classes necessarily gives one with at least
a fraction of total weight. Thus coloring costs cannot vanish by
reweighting the original graph. -/
theorem class_weight_barrier (C : Finset Nat) (W : Nat→Nat)
    (B : Nat) (hcap : ∀ c∈C,W c≤B) : (∑ c∈C,W c)≤C.card*B := by
  calc
    _ ≤ ∑ c∈C,B := sum_le_sum hcap
    _ = _ := by simp
#print axioms weighted_hit_edge
#print axioms class_weight_barrier
end Erdos287
