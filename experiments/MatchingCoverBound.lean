module
public import ExceptionalPairTransfer
public import ExceptionMatching
@[expose] public section
namespace Erdos287
open Finset
/-- A maximal matching's labels cover every edge. If each label
is incident to at most D candidates, the number of candidates is
at most 2D times the size of the matching. -/
theorem maximal_matching_cover_bound (C S : Finset ℕ) (f g : ℕ→ℕ) (D : ℕ)
    (hS : S⊆C)
    (hcov : ∀ n∈C,∃ m∈S,f n=f m ∨ f n=g m ∨ g n=f m ∨ g n=g m)
    (hdeg : ∀ p∈(S.image f ∪ S.image g),
      (C.filter (fun n=>f n=p)).card+(C.filter (fun n=>g n=p)).card≤D) :
    C.card≤2*S.card*D := by
  classical
  let E := S.image f ∪ S.image g
  have hE : E.card≤2*S.card := by
    have h := card_union_le (S.image f) (S.image g)
    have h1 : (S.image f).card≤S.card := card_image_le
    have h2 : (S.image g).card≤S.card := card_image_le
    dsimp [E]; omega
  have hcov' : C⊆(C.filter (fun n=>f n∈E))∪(C.filter (fun n=>g n∈E)) := by
    intro n hn
    obtain ⟨m,hm,h⟩ := hcov n hn
    have hf : f m∈E := mem_union.mpr (Or.inl (mem_image_of_mem f hm))
    have hg : g m∈E := mem_union.mpr (Or.inr (mem_image_of_mem g hm))
    rcases h with e|e|e|e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,e.symm ▸ hf⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,e.symm ▸ hg⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,e.symm ▸ hf⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,e.symm ▸ hg⟩))
  calc
    _ ≤ (C.filter (fun n=>f n∈E)).card+(C.filter (fun n=>g n∈E)).card :=
      (card_le_card hcov').trans (card_union_le _ _)
    _ ≤ (∑ p∈E,(C.filter (fun n=>f n=p)).card)+(∑ p∈E,(C.filter (fun n=>g n=p)).card) :=
      Nat.add_le_add (bad_label_weight_bound C E f) (bad_label_weight_bound C E g)
    _ = ∑ p∈E,((C.filter (fun n=>f n=p)).card+(C.filter (fun n=>g n=p)).card) := by rw [sum_add_distrib]
    _ ≤ ∑ _p∈E,D := sum_le_sum hdeg
    _ = E.card*D := by simp
    _ ≤ 2*S.card*D := Nat.mul_le_mul_right _ hE

#print axioms maximal_matching_cover_bound
end Erdos287

namespace Erdos287
open Finset
/-- Any matching known to cover all candidate edges yields a
surviving good pair when the total count exceeds 2D times the
exception count. This exposes the exact price of greedy matching. -/
theorem matching_cover_survivor (C S E : Finset ℕ) (f g : ℕ→ℕ) (D : ℕ)
    (hS : S⊆C)
    (hcov : ∀ n∈C,∃ m∈S,f n=f m ∨ f n=g m ∨ g n=f m ∨ g n=g m)
    (hdeg : ∀ p∈(S.image f ∪ S.image g),
      (C.filter (fun n=>f n=p)).card+(C.filter (fun n=>g n=p)).card≤D)
    (hf : Set.InjOn f (↑S:Set ℕ)) (hg : Set.InjOn g (↑S:Set ℕ))
    (hcross : ∀ n∈S,∀ m∈S,f n≠g m)
    (hC : 2*E.card*D<C.card) :
    ∃ n∈C,f n∉E ∧ g n∉E := by
  have hh := maximal_matching_cover_bound C S f g D hS hcov hdeg
  have hcard : E.card<S.card := by
    by_contra hn
    have hm : 2*S.card≤2*E.card := Nat.mul_le_mul_left _ (by omega)
    have hml := Nat.mul_le_mul_right D hm
    omega
  obtain ⟨n,hn,h1,h2⟩ := matching_survives_bad_labels S E f g hf hg hcross hcard
  exact ⟨n,hS hn,h1,h2⟩

#print axioms matching_cover_survivor
end Erdos287
