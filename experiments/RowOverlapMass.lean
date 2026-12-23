module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- A row's maximum retained count bounds the total count over
two disjoint rows. Adjacency lower bounds then give a joint
constraint even where each row individually permits many patterns. -/
theorem disjoint_rows_budget (A B S : Finset ℕ) (K L : ℕ)
    (hA : (A∩S).card≤K) (hB : (B∩S).card≤L)
    (hdisj : Disjoint A B) :
    ((A∪B)∩S).card≤K+L := by
  rw [Finset.union_inter_distrib_right]
  have hd : Disjoint (A∩S) (B∩S) :=
    hdisj.mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  rw [Finset.card_union_of_disjoint hd]
  exact Nat.add_le_add hA hB

#print axioms disjoint_rows_budget
end Erdos287
