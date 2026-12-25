import Mathlib.Tactic
open scoped BigOperators
namespace SharpMomentFloor
def balanced (q : ℤ) (cut i : ℕ) : ℤ := q+i+(if cut ≤ i then 1 else 0)

theorem balanced_gap (q : ℤ) (cut i j : ℕ) (h : i<j) :
    balanced q cut i < balanced q cut j := by
  unfold balanced
  split <;> split <;> omega

theorem no_reverse_crossing (q : ℤ) (cut r : ℕ) (x : ℕ→ℤ)
    (hg : ∀ i j, i<j → j<r → (j:ℤ)-i ≤ x j-x i)
    (i j : ℕ) (hij : i<j) (hj : j<r)
    (hi : balanced q cut i < x i) :
    balanced q cut j ≤ x j := by
  have h := hg i j hij hj
  unfold balanced at hi ⊢
  split at hi <;> split <;> omega

theorem balanced_square_minimum (q : ℤ) (cut r : ℕ) (x : ℕ→ℤ)
    (hg : ∀ i j, i<j → j<r → (j:ℤ)-i ≤ x j-x i)
    (hm : ∑ i∈Finset.range r,x i = ∑ i∈Finset.range r,balanced q cut i) :
    (∑ i∈Finset.range r,(balanced q cut i)^2) ≤ ∑ i∈Finset.range r,(x i)^2 := by
  classical
  let z := balanced q cut
  let S := Finset.range r
  let P := S.filter (fun i=>z i<x i)
  have hz : ∑ i∈S,(x i-z i)=0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hm
  by_cases hp : P.Nonempty
  · let j := P.min' hp
    have hj : j∈P := Finset.min'_mem P hp
    have hjr : j<r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hjp : z j<x j := (Finset.mem_filter.mp hj).2
    let C := x j+z j
    have hn : ∀ i∈S, 0≤(x i-z i)*(x i+z i-C) := by
      intro i hi
      have hir := Finset.mem_range.mp hi
      rcases lt_trichotomy i j with hij|hij|hij
      · have hnot : ¬ z i<x i := by
          intro h
          have hle := Finset.min'_le P i (Finset.mem_filter.mpr ⟨hi,h⟩)
          change j ≤ i at hle
          omega
        have hxi := hg i j hij hjr
        have hzi := balanced_gap q cut i j hij
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        change x i+z i-(x j+z j) ≤ 0
        change z i<z j at hzi
        omega
      · subst i; simp [C]
      · have hcross := no_reverse_crossing q cut r x hg j i hij hir hjp
        have hxi := hg j i hij hir
        have hzi := balanced_gap q cut j i hij
        apply mul_nonneg (by exact sub_nonneg.mpr hcross)
        change 0 ≤ x i+z i-(x j+z j)
        change z j<z i at hzi
        omega
    have hsum := Finset.sum_nonneg hn
    have he : (∑ i∈S,(x i-z i)*(x i+z i-C)) =
      (∑ i∈S,(x i)^2)-(∑ i∈S,(z i)^2)-C*(∑ i∈S,(x i-z i)) := by
      simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi; ring
    rw [he,hz,mul_zero,sub_zero] at hsum
    exact sub_nonneg.mp hsum
  · have hnon : ∀ i∈S, x i≤z i := by
      intro i hi
      by_contra! h
      exact hp ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    have he : ∀ i∈S, x i=z i := by
      intro i hi
      by_contra h
      have hs : 0 < ∑ l∈S,(z l-x l) := by
        apply Finset.sum_pos' (fun l hl => sub_nonneg.mpr (hnon l hl))
        exact ⟨i,hi,by have := hnon i hi; omega⟩
      rw [Finset.sum_sub_distrib,hm] at hs
      linarith
    exact le_of_eq (Finset.sum_congr rfl (fun i hi => by rw [he i hi]))

theorem balanced_sum (q : ℤ) (cut r : ℕ) (hc : cut≤r) :
    (∑ i∈Finset.range r,balanced q cut i) =
    (r:ℤ)*q+(∑ i∈Finset.range r,(i:ℤ))+((r-cut:ℕ):ℤ) := by
  induction r with
  | zero =>
    have h : cut = 0 := by omega
    simp [h]
  | succ r ih =>
    by_cases h : cut≤r
    · rw [Finset.sum_range_succ,Finset.sum_range_succ,ih h]
      unfold balanced
      simp [h]
      push_cast
      have hz : ((r+1-cut:ℕ):ℤ)=((r-cut:ℕ):ℤ)+1 := by omega
      rw [hz]
      have hc' : ((r-cut:ℕ):ℤ)=(r:ℤ)-cut := by omega
      rw [hc']
      ring
    · have hcut : cut = r+1 := by omega
      subst cut
      have h' : ∑ i∈Finset.range (r+1),balanced q (r+1) i =
          ∑ i∈Finset.range (r+1), (q+(i:ℤ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh : ¬ r+1 ≤ i := by have := Finset.mem_range.mp hi; omega
        simp [balanced,hh]
      rw [h',Finset.sum_add_distrib]
      simp

theorem sharper_than_variance (x : ℕ→ℤ)
    (hg : ∀ i j : ℕ, i<j → j<3 → (j:ℤ)-i ≤ x j-x i)
    (hm : ∑ i∈Finset.range 3,x i=4)
    (hn : ∑ i∈Finset.range 3,(x i)^2=8) : False := by
  have hh : (∑ i∈Finset.range 3,balanced 0 2 i)=4 := by decide
  have hsq : (∑ i∈Finset.range 3,(balanced 0 2 i)^2)=10 := by decide
  have h := balanced_square_minimum 0 2 3 x hg (hm.trans hh.symm)
  rw [hsq,hn] at h
  omega

#print axioms sharper_than_variance
#print axioms balanced_sum
#print axioms balanced_square_minimum
end SharpMomentFloor
