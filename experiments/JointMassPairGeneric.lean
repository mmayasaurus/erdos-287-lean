module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A shared adjacency constraint can reduce the sum of two row
maxima. If every selected pair of adjacent sites must include at
least one, it is enough to bound the two mutually exclusive branches. -/
theorem pair_mass_max (A B S : Finset Nat) (w : Nat→Nat)
    (a b : Nat) (U V Ua Vb : Nat)
    (hgap : a∈S ∨ b∈S)
    (hA : ∑ d∈A∩S,w d≤U) (hB : ∑ d∈B∩S,w d≤V)
    (hAa : a∈S → ∑ d∈A∩S,w d≤Ua)
    (hBb : b∈S → ∑ d∈B∩S,w d≤Vb) :
    (∑ d∈A∩S,w d)+(∑ d∈B∩S,w d) ≤ max (Ua+V) (U+Vb) := by
  rcases hgap with ha|hb
  · exact (Nat.add_le_add (hAa ha) hB).trans (Nat.le_max_left _ _)
  · exact (Nat.add_le_add hA (hBb hb)).trans (Nat.le_max_right _ _)
#print axioms pair_mass_max
end Erdos287
