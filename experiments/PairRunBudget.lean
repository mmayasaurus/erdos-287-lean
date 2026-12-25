module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open Finset

/-- Model a pair by its left/right selection bits. Each pair is
covered, and consecutive pairs cover the two middle positions. -/
def pairCover (l r : ℕ→Bool) (N : ℕ) : Prop :=
  (∀ i < N, l i=true∨r i=true) ∧ (∀ (i : ℕ), (i+1 < N) → (r i=true ∨ l (i+1)=true))

def doubleAt (l r : ℕ→Bool) (i : ℕ) : Prop := l i=true∧r i=true

theorem forced_left_right_double (l r : ℕ→Bool) (N a b : ℕ)
    (hcov : pairCover l r N) (hab : a<b) (hb : b<N)
    (ha : r a=false) (hbl : l b=false) :
    ∃ k∈Ioo a b,doubleAt l r k := by
  by_contra hn
  push_neg at hn
  have hstep : ∀ (i : ℕ), (i ≤ b-a) → r (a+i) = false := by
    intro i hi
    induction i with
    | zero=>simpa using ha
    | succ j ih=>
      have hj : a+j<b := by omega
      have hr := ih (by omega)
      have hl := (hcov.2 (a+j) (by omega)).resolve_left (by simp [hr])
      have he : a+j+1≤b := by omega
      by_cases heq : a+j+1=b
      · have h' : l b=true := by rwa [heq] at hl
        simp [hbl] at h'
      · have hm : a+j+1∈Ioo a b := mem_Ioo.mpr ⟨by omega,by omega⟩
        have hn' := hn (a+j+1) hm
        have hfalse : r (a+j+1)=false := by
          cases hh : r (a+j+1)
          · rfl
          · exact False.elim (hn' ⟨hl,hh⟩)
        exact hfalse
  have h := hstep (b-a) le_rfl
  rw [Nat.add_sub_of_le hab.le] at h
  rcases hcov.1 b hb with h1|h1
  · rw [hbl] at h1; contradiction
  · rw [h] at h1; contradiction

/-- Disjoint transition intervals each require a double pair.
A saturated count budget leaves no doubles outside their union. -/
theorem double_budget_saturation (I : Finset ℕ) (R : ℕ→Finset ℕ) (D : Finset ℕ)
    (hdis : ∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hreq : ∀ i∈I,(D∩R i).Nonempty)
    (hbudget : D.card≤I.card) :
    D⊆I.biUnion R ∧ ∀ i∈I,(D∩R i).card=1 := by
  classical
  let Q := fun i=>D∩R i
  have hQ : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j) := by
    intro i hi j hj hn
    exact (hdis i hi j hj hn).mono inter_subset_right inter_subset_right
  have hsub : I.biUnion Q⊆D := by
    intro d hd
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp hd
    exact (mem_inter.mp hd').1
  have hsum : (I.biUnion Q).card=∑ i∈I,(Q i).card := card_biUnion hQ
  have hmin : I.card≤∑ i∈I,(Q i).card := by
    simpa using sum_le_sum (fun i hi=>show (1:ℕ)≤(Q i).card from card_pos.mpr (hreq i hi))
  have hle := card_le_card hsub
  have heq : (I.biUnion Q).card=D.card := by omega
  have hU : I.biUnion Q=D := eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro d hd
    have hh : d∈I.biUnion Q := hU.symm ▸ hd
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp hh
    exact mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hd').2⟩
  · intro i hi
    have hp : 1≤(Q i).card := card_pos.mpr (hreq i hi)
    by_contra hn
    have hi2 : 2≤(Q i).card := by change ¬(Q i).card=1 at hn; omega
    have hs : (I.erase i).card≤∑ j∈I.erase i,(Q j).card := by
      simpa using sum_le_sum (fun j hj=>show (1:ℕ)≤(Q j).card from card_pos.mpr (hreq j (mem_erase.mp hj).2))
    have he := sum_erase_add I (fun j=>(Q j).card) hi
    change (∑ j∈I.erase i,(Q j).card)+(Q i).card=∑ j∈I,(Q j).card at he
    rw [card_erase_of_mem hi] at hs
    omega

#print axioms forced_left_right_double
#print axioms double_budget_saturation
end Erdos287
