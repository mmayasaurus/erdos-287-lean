module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- A local completion family that attains every residue for each fixed
pattern cannot force any of those fixed bits. This is the exact logical
application of a restricted sumset saturation theorem. -/
theorem saturated_row_no_forced {α : Type*} [DecidableEq α]
    (S : Finset α) (p : ℕ) (w : α→ℕ)
    (T : Finset α) (hT : T⊆S) (hp : 0<p)
    (hsat : ∀ r<p,∃ U⊆S \ T,(∑ i∈U,w i)%p=r)
    (F : Finset α) (hF : F⊆T) :
    ∃ M⊆S,M∩T=F∧(∑ i∈M,w i)%p=0 := by
  classical
  let v := (∑ i∈F,w i)%p
  let r := (p-v)%p
  have hr : r<p := Nat.mod_lt _ hp
  obtain ⟨U,hU,hres⟩ := hsat r hr
  have hdis : Disjoint F U := by
    rw [Finset.disjoint_left]
    intro i hi hu
    exact (Finset.mem_sdiff.mp (hU hu)).2 (hF hi)
  refine ⟨F∪U,Finset.union_subset (hF.trans hT) (hU.trans Finset.sdiff_subset),?_,?_⟩
  · ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,ht⟩
      · exact h
      · exact False.elim ((Finset.mem_sdiff.mp (hU h)).2 ht)
    · intro h
      exact ⟨Or.inl h,hF h⟩
  · rw [Finset.sum_union hdis,Nat.add_mod,hres]
    change (v+r)%p=0
    have hv : v<p := Nat.mod_lt _ hp
    by_cases hz : v=0
    · simp [r,hz]
    · have hsub : p-v<p := by omega
      rw [show r=p-v from Nat.mod_eq_of_lt hsub]
      rw [show v+(p-v)=p by omega,Nat.mod_self]

/-- A finite saturated completion certificate: fixing any pattern in T,
even all of it, still allows exact cancellation in the local row. -/
theorem saturated_row_both_choices {α : Type*} [DecidableEq α]
    (S T : Finset α) (p : ℕ) (w : α→ℕ)
    (hT : T⊆S) (hp : 0<p)
    (hsat : ∀ r<p,∃ U⊆S \ T,(∑ i∈U,w i)%p=r)
    (i : α) (hi : i∈T) :
    (∃ M⊆S,i∈M∧(∑ j∈M,w j)%p=0) ∧
    (∃ M⊆S,i∉M∧(∑ j∈M,w j)%p=0) := by
  obtain ⟨M,hM,hMT,hMres⟩ := saturated_row_no_forced S p w T hT hp hsat {i} (by simpa)
  obtain ⟨N,hN,hNT,hNres⟩ := saturated_row_no_forced S p w T hT hp hsat ∅ (by simp)
  refine ⟨⟨M,hM,?_,hMres⟩,⟨N,hN,?_,hNres⟩⟩
  · have h : i∈M∩T := by rw [hMT];simp
    exact (Finset.mem_inter.mp h).1
  · intro h
    have hh : i∈N∩T := Finset.mem_inter.mpr ⟨h,hi⟩
    simp [hNT] at hh
#print axioms saturated_row_no_forced
#print axioms saturated_row_both_choices
end Erdos287

namespace Erdos287
/-- Conditional restricted-sumset criterion: a fixed-cardinality
restricted-sumset saturation hypothesis already suffices to defeat
unary and arbitrary pattern pruning. -/
theorem fixed_card_saturated_pattern {α : Type*} [DecidableEq α]
    (S T : Finset α) (p h : ℕ) (w : α→ℕ) (F : Finset α)
    (hT : T⊆S) (hF : F⊆T) (hp : 0<p)
    (hsat : ∀ r<p,∃ U⊆S \ T,U.card=h∧(∑ i∈U,w i)%p=r) :
    ∃ M⊆S,M∩T=F∧M.card=F.card+h∧(∑ i∈M,w i)%p=0 := by
  classical
  let v := (∑ i∈F,w i)%p
  let r := (p-v)%p
  have hr : r<p := Nat.mod_lt _ hp
  obtain ⟨U,hU,hcard,hres⟩ := hsat r hr
  have hdis : Disjoint F U := by
    rw [Finset.disjoint_left]
    intro i hi hu
    exact (Finset.mem_sdiff.mp (hU hu)).2 (hF hi)
  refine ⟨F∪U,Finset.union_subset (hF.trans hT) (hU.trans Finset.sdiff_subset),?_,?_,?_⟩
  · ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,ht⟩
      · exact h
      · exact False.elim ((Finset.mem_sdiff.mp (hU h)).2 ht)
    · intro h
      exact ⟨Or.inl h,hF h⟩
  · rw [Finset.card_union_of_disjoint hdis,hcard]
  · rw [Finset.sum_union hdis,Nat.add_mod,hres]
    change (v+r)%p=0
    have hv : v<p := Nat.mod_lt _ hp
    by_cases hz : v=0
    · simp [r,hz]
    · have hsub : p-v<p := by omega
      rw [show r=p-v from Nat.mod_eq_of_lt hsub]
      rw [show v+(p-v)=p by omega,Nat.mod_self]
#print axioms fixed_card_saturated_pattern
end Erdos287
