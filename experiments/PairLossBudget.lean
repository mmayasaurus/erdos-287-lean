module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- Each adjacent pair must retain one endpoint, so the pair's mass
can be bounded by the larger of two conditional totals. -/
theorem pair_mass_bound (x y U V u v : Nat) (A B : Prop)
    (hx : x≤U) (hy : y≤V) (ha : A→x≤u) (hb : B→y≤v)
    (hgap : A∨B) : x+y≤max (u+V) (U+v) := by
  rcases hgap with h|h
  · exact (Nat.add_le_add (ha h) hy).trans (le_max_left _ _)
  · exact (Nat.add_le_add hx (hb h)).trans (le_max_right _ _)
/-- Losses from prime-disjoint pairs add without double counting. -/
theorem paired_loss_sum (I : Finset Nat) (x y U V L : Nat→Nat)
    (h : ∀ i∈I,x i+y i+L i≤U i+V i) :
    (∑ i∈I,(x i+y i))+(∑ i∈I,L i)≤∑ i∈I,(U i+V i) := by
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum h
#print axioms pair_mass_bound
#print axioms paired_loss_sum
end Erdos287
