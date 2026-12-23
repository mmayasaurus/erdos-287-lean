module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A collection of pairwise disjoint denominator rows, plus any
nonoverlapping forced sites, yields an aggregate lower mass bound.
This permits weighting each exact cardinality-conditioned row envelope. -/
theorem two_row_mass_envelope (S A B F : Finset ℕ) (w : ℕ→ℕ) (a b d D : Nat)
    (ha : a≤∑ i∈A∩S,w i) (hb : b≤∑ i∈B∩S,w i)
    (hf : F⊆S) (hd : d≤∑ i∈F,w i)
    (hab : Disjoint A B) (haf : Disjoint A F) (hbf : Disjoint B F)
    (hs : ∑ i∈S,w i=D) : a+b+d≤D := by
  have h1 : Disjoint (A∩S) (B∩S) := hab.mono inter_subset_left inter_subset_left
  have h2 : Disjoint ((A∩S)∪(B∩S)) F := by
    rw [disjoint_union_left]
    exact ⟨haf.mono_left inter_subset_left,hbf.mono_left inter_subset_left⟩
  have hsub : ((A∩S)∪(B∩S))∪F⊆S := union_subset
    (union_subset inter_subset_right inter_subset_right) hf
  have h := sum_le_sum_of_subset_of_nonneg hsub (f:=w) (fun i _ _=>Nat.zero_le _)
  rw [sum_union h2,sum_union h1,hs] at h
  omega
#print axioms two_row_mass_envelope
end Erdos287
