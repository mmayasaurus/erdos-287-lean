import PrimeIncidenceBudget
open scoped BigOperators
/-- A total site count with row cap C gives a lower bound on the
number of rows above a prescribed small threshold t. -/
theorem rich_count_bound {I : Type*} [DecidableEq I]
    (P : Finset I) (f : I→ℕ) (C t : ℕ)
    (hC : ∀ i∈P,f i≤C) :
    ∑ i∈P,f i≤(P.filter fun i=>t≤f i).card*C+P.card*t := by
  classical
  let A := P.filter fun i=>t≤f i
  have hA : A⊆P := Finset.filter_subset _ _
  have hsum : ∑ i∈P,f i=(∑ i∈P\A,f i)+(∑ i∈A,f i) := (Finset.sum_sdiff hA).symm
  rw [hsum]
  have hsmall : ∑ i∈P\A,f i≤(P\A).card*t := by
    calc
      _ ≤ ∑ _∈P\A,t := Finset.sum_le_sum fun i hi=>by
        obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hi
        have hh : ¬t≤f i := fun he=>hn (Finset.mem_filter.mpr ⟨hp,he⟩)
        omega
      _ = _ := by simp
  have hbig : ∑ i∈A,f i≤A.card*C := by
    calc
      _ ≤ ∑ _∈A,C := Finset.sum_le_sum fun i hi=>hC i (hA hi)
      _ = _ := by simp
  have hc := Nat.mul_le_mul_right t (Finset.card_le_card (Finset.sdiff_subset : P\A⊆P))
  change (∑ i∈P\A,f i)+(∑ i∈A,f i)≤A.card*C+P.card*t
  omega
#print axioms rich_count_bound
/-- Two types of rich row must overlap if combined incidence exceeds
the maximum possible total with disjoint rich rows. -/
theorem rich_overlap_from_incidence {I : Type*} [DecidableEq I]
    (P : Finset I) (f g : I→ℕ) (C t : ℕ)
    (hf : ∀ i∈P,f i≤C) (hg : ∀ i∈P,g i≤C)
    (h : P.card*C+2*P.card*t < (∑ i∈P,f i)+(∑ i∈P,g i)) :
    ∃ i∈P,t≤f i ∧ t≤g i := by
  classical
  let A := P.filter fun i=>t≤f i
  let B := P.filter fun i=>t≤g i
  have hf' := rich_count_bound P f C t hf
  have hg' := rich_count_bound P g C t hg
  change (∑ i∈P,f i)≤A.card*C+P.card*t at hf'
  change (∑ i∈P,g i)≤B.card*C+P.card*t at hg'
  by_contra hn
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact hn ⟨i,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩
  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun i=>t≤f i) P) (Finset.filter_subset (fun i=>t≤g i) P))
  change (A∪B).card≤P.card at hc
  rw [Finset.card_union_of_disjoint hd] at hc
  have hmul := Nat.mul_le_mul_right C hc
  rw [Nat.add_mul] at hmul
  rw [show 2*P.card*t = P.card*t+P.card*t by ring] at h
  omega
#print axioms rich_overlap_from_incidence

/-- Sharper incidence overlap with per-row caps and the exact contribution
needed to avoid simultaneous richness. -/
theorem weighted_rich_overlap {I : Type*} [DecidableEq I]
    (P : Finset I) (f g C t u : I→ℕ)
    (hf : ∀ i∈P,f i≤C i) (hg : ∀ i∈P,g i≤C i)
    (h : (∑ i∈P,(C i+max (t i) (u i))) < (∑ i∈P,(f i+g i))) :
    ∃ i∈P,t i≤f i ∧ u i≤g i := by
  by_contra hn
  have hh : (∑ i∈P,(f i+g i)) ≤ ∑ i∈P,(C i+max (t i) (u i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hnot : ¬(t i≤f i ∧ u i≤g i) := fun h=>hn ⟨i,hi,h⟩
    have ha := hf i hi
    have hb := hg i hi
    by_cases ht : t i≤f i
    · have hu : ¬u i≤g i := fun hu=>hnot ⟨ht,hu⟩
      have hm := le_max_right (t i) (u i)
      omega
    · have hm := le_max_left (t i) (u i)
      omega
  exact (not_le_of_gt h) hh
#print axioms weighted_rich_overlap
/-- Since safe removals and holes partition disjoint positions inside one
row, the simple cap already bounds both together. This explains why
a naive sum-of-incidences greater than total row capacity is impossible. -/
theorem disjoint_row_capacity {I : Type*} [DecidableEq I]
    (R O U : Finset I) (hR : R⊆U) (hO : O⊆U) (hd : Disjoint R O) :
    R.card+O.card≤U.card := by
  rw [←Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset hR hO)
#print axioms disjoint_row_capacity

/-- More useful overlap criterion when the rich-row supports themselves
have weighted capacity, rather than summing both categories into an
impossible disjoint-position bound. -/
theorem weighted_support_overlap {I : Type*} [DecidableEq I]
    (P A B : Finset I) (w : I→ℕ) (hA : A⊆P) (hB : B⊆P)
    (h : (∑ i∈P,w i)<(∑ i∈A,w i)+(∑ i∈B,w i)) :
    ∃ i∈A,i∈B := by
  by_contra hn
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun i ha hb=>hn ⟨i,ha,hb⟩)
  have hu : ∑ i∈A∪B,w i≤∑ i∈P,w i := Finset.sum_le_sum_of_subset (Finset.union_subset hA hB)
  rw [Finset.sum_union hd] at hu
  omega
#print axioms weighted_support_overlap
