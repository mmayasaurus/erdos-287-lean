module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- Each vertex in a gap-valid omitted set must have its right
neighbor retained (when that neighbor stays in the interval).
The map is injective, so there are at least as many retained as
omitted vertices away from the endpoint. -/
theorem omission_right_neighbors (U F S : Finset ℕ)
    (hF : F⊆U) (hd : Disjoint F S)
    (hnext : ∀ i ∈ F, i+1∈U)
    (hgap : ∀ i ∈ U, i+1∈U → i∈S ∨ i+1∈S) :
    F.card ≤ S.card := by
  classical
  apply card_le_card_of_injOn (fun i : ℕ => i+1)
  · intro i hi
    exact (hgap i (hF hi) (hnext i hi)).resolve_left
      (fun hs => Finset.disjoint_left.mp hd hi hs)
  · intro i _ j _ he
    change i+1=j+1 at he
    omega

#print axioms omission_right_neighbors
end Erdos287
