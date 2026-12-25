module
public import FlipSignVariation
public import AlternatingRunRow
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- Difference of two switch indicators, with thresholds u and v.
The sign is constant on every site where the indicators differ. -/
def stripeDiff (u v i : ℕ) : ℚ :=
  (if u ≤ i then 1 else 0)-(if v ≤ i then 1 else 0)

theorem stripeDiff_nonneg (u v i : ℕ) (h : u≤v) : 0≤stripeDiff u v i := by
  by_cases h2 : v ≤ i
  · have h1 := h.trans h2
    simp [stripeDiff,h1,h2]
  · by_cases h1 : u ≤ i <;> simp [stripeDiff,h1,h2]

theorem stripeDiff_nonpos (u v i : ℕ) (h : v≤u) : stripeDiff u v i≤0 := by
  by_cases h1 : u ≤ i
  · have h2 := h.trans h1
    simp [stripeDiff,h1,h2]
  · by_cases h2 : v ≤ i <;> simp [stripeDiff,h1,h2]

theorem stripeDiff_constant_sign (u v i j : ℕ)
    (hi : stripeDiff u v i≠0) (hj : stripeDiff u v j≠0) :
    0<stripeDiff u v i*stripeDiff u v j := by
  rcases le_total u v with h|h
  · exact mul_pos (lt_of_le_of_ne (stripeDiff_nonneg u v i h) (Ne.symm hi))
      (lt_of_le_of_ne (stripeDiff_nonneg u v j h) (Ne.symm hj))
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (stripeDiff_nonpos u v i h) hi)
      (lt_of_le_of_ne (stripeDiff_nonpos u v j h) hj)

/-- A monotone Boolean stripe has a unique threshold (possibly N). -/
theorem monotone_stripe_threshold (b : ℕ→Bool) (N : ℕ)
    (h : ∀ i < N, b i=true → b (i+1)=true) :
    ∃ t ≤ N, ∀ i < N, b i=true ↔ t ≤ i := by
  classical
  by_cases he : ∃ i < N, b i=true
  · let t := Nat.find he
    have ht := Nat.find_spec he
    refine ⟨t,ht.1.le,fun i hi=>⟨?_,?_⟩⟩
    · intro hb
      exact Nat.find_min' he ⟨hi,hb⟩
    · intro hti
      exact one_choice_run_monotone b N h t i hti hi.le ht.2
  · refine ⟨N,le_rfl,fun i hi=>⟨?_,?_⟩⟩
    · intro hb; exact False.elim (he ⟨i,hi,hb⟩)
    · intro hit; omega

/-- On four or fewer ordered stripes, if the direction is alternating
after possibly inserting empty blocks, equal count, first two moments,
and exact mass imply identical choices. This theorem directly composes
the threshold sign and four-block interpolation certificates. -/
theorem stripe_four_block_unique (I : Finset ℕ) (x : ℕ→ℚ)
    (u v : ℕ→ℕ) (a b c σ : ℚ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hσ : σ≠0)
    (hx : ∀ i∈I,0<x i)
    (h0 : ∑ i∈I,stripeDiff (u i) (v i) i=0)
    (h1 : ∑ i∈I,stripeDiff (u i) (v i) i*x i=0)
    (h2 : ∑ i∈I,stripeDiff (u i) (v i) i*(x i)^2=0)
    (hm : ∑ i∈I,stripeDiff (u i) (v i) i*(1/(x i)-1/(x i+1))=0)
    (hs : ∀ i∈I,stripeDiff (u i) (v i) i≠0→
      (x i<a ∧ σ*stripeDiff (u i) (v i) i<0)∨
      (a<x i ∧ x i<b ∧ 0<σ*stripeDiff (u i) (v i) i)∨
      (b<x i ∧ x i<c ∧ σ*stripeDiff (u i) (v i) i<0)∨
      (c<x i ∧ 0<σ*stripeDiff (u i) (v i) i)) :
    ∀ i∈I,stripeDiff (u i) (v i) i=0 := by
  classical
  let e := fun i=>stripeDiff (u i) (v i) i
  let J := I.filter (fun i=>e i≠0)
  have hg (w : ℕ→ℚ) : (∑ i∈J,e i*w i)=∑ i∈I,e i*w i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : e i=0 <;> simp [e,h]
  have hJ : J=∅ := by
    by_contra hne
    have hne' : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    apply flip_four_block_obstruction J x e a b c σ hne' ha hab hbc hσ
    · intro i hi; exact hx i (mem_filter.mp hi).1
    · have h := hg (fun _=>1); simpa [e,h0] using h
    · rw [hg x]; exact h1
    · rw [hg (fun i=>(x i)^2)]; exact h2
    · rw [hg (fun i=>1/(x i)-1/(x i+1))]; exact hm
    · intro i hi; exact hs i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  intro i hi
  by_contra hn
  have hj : i∈J := mem_filter.mpr ⟨hi,hn⟩
  rw [hJ] at hj
  simp at hj

#print axioms stripeDiff_constant_sign
#print axioms monotone_stripe_threshold
#print axioms stripe_four_block_unique
end Erdos287
