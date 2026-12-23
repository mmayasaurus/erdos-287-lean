module
public import ExceptionalPairLoss
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- A finer removal bound: individual prime-degree weights rather
than a uniform worst-case bound. -/
theorem bad_label_weight_bound (C E : Finset ℕ) (f : ℕ→ℕ) :
    (C.filter (fun n=>f n∈E)).card≤∑ p∈E,(C.filter (fun n=>f n=p)).card := by
  classical
  have he : C.filter (fun n=>f n∈E)= E.biUnion (fun p=>C.filter (fun n=>f n=p)) := by
    ext n
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hn,hm⟩
      exact ⟨f n,hm,hn,rfl⟩
    · rintro ⟨p,hp,hn,e⟩
      exact ⟨hn,e ▸ hp⟩
  rw [he]
  exact card_biUnion_le

theorem weighted_bad_label_survivor (C E : Finset ℕ) (f g : ℕ→ℕ)
    (hC : (∑ p∈E, ((C.filter (fun n=>f n=p)).card+
      (C.filter (fun n=>g n=p)).card)) < C.card) :
    ∃ n∈C,f n∉E ∧ g n∉E := by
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
  have h1 := bad_label_weight_bound C E f
  have h2 := bad_label_weight_bound C E g
  rw [sum_add_distrib] at hC
  omega

#print axioms weighted_bad_label_survivor
end Erdos287
