module
public import RowNumeratorException
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Filter
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- If a candidate family has bounded-size fibers under its prime label,
deleting bad labels destroys only B candidates per bad label. -/
theorem bad_label_fiber_bound (C E : Finset ℕ) (f : ℕ→ℕ) (B : ℕ)
    (h : ∀ p∈E,(C.filter (fun n=>f n=p)).card≤B) :
    (C.filter (fun n=>f n∈E)).card≤E.card*B := by
  classical
  have he : C.filter (fun n=>f n∈E)= E.biUnion (fun p=>C.filter (fun n=>f n=p)) := by
    ext n
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hn,hm⟩
      exact ⟨f n,hm,hn,rfl⟩
    · rintro ⟨p,hp,hn,he⟩
      exact ⟨hn,he ▸ hp⟩
  rw [he]
  calc
    _ ≤ ∑ p∈E,(C.filter (fun n=>f n=p)).card := card_biUnion_le
    _ ≤ ∑ _p∈E,B := sum_le_sum h
    _ = E.card*B := by simp

/-- Two labels, one per consecutive integer: if the candidate count
exceeds the two exceptional-fiber budgets, at least one pair survives. -/
theorem two_bad_label_survivor (C E : Finset ℕ) (f g : ℕ→ℕ) (B : ℕ)
    (hf : ∀ p∈E,(C.filter (fun n=>f n=p)).card≤B)
    (hg : ∀ p∈E,(C.filter (fun n=>g n=p)).card≤B)
    (hC : 2*(E.card*B)<C.card) :
    ∃ n∈C, f n∉E ∧ g n∉E := by
  classical
  by_contra hn
  have hcov : C⊆(C.filter (fun n=>f n∈E))∪(C.filter (fun n=>g n∈E)) := by
    intro n hm
    by_cases hf' : f n∈E
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,hf'⟩))
    · have hg' : g n∈E := by
        by_contra hh
        exact hn ⟨n,hm,hf',hh⟩
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,hg'⟩))
  have hh := (card_le_card hcov).trans (card_union_le _ _)
  have h1 := bad_label_fiber_bound C E f B hf
  have h2 := bad_label_fiber_bound C E g B hg
  omega

#print axioms bad_label_fiber_bound
#print axioms two_bad_label_survivor
end Erdos287
