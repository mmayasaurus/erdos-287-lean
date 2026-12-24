module
public import AnchorPrefixBudget
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- The deficit at any position before the pivot is exactly the number
of unit gaps before that position. -/
theorem prefix_unit_gap_count (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b=a+ys.length+t) (i : Nat) (hi : i ≤ t) :
    ∑ k  ∈  Finset.range i, (if ∃ h : k+1 < (a::ys).length,
        (a::ys)[k+1]'h = (a::ys)[k]'(by omega)+1 then 1 else 0) =
    a+2*i-(a::ys)[i]'(by simp;omega) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have hi' : i+1<(a::ys).length := by simp;omega
    have h := smallGaps_next (a::ys) hg i hi'
    have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered _ hg) i (i+1) (by omega) hi' (by omega)
    have hd := gap_index_distance (a::ys) hg 0 i (by omega) (by omega)
    simp only [List.getElem_cons_zero] at hd
    by_cases h' : (a::ys)[i+1]'hi' = (a::ys)[i]'(by omega)+1
    · have hyes : ∃ h : i+1<(a::ys).length, (a::ys)[i+1]'h=(a::ys)[i]'(by omega)+1 := ⟨hi',h'⟩
      simp only [if_pos hyes]
      omega
    · have hno : ¬∃ h : i+1<(a::ys).length, (a::ys)[i+1]'h=(a::ys)[i]'(by omega)+1 := by
        rintro ⟨_,h⟩
        exact h' h
      simp only [if_neg hno]
      omega
/-- Distinct certified unit gaps in the prefix imply a rectangular
displacement budget, even if many other choices are still unknown. -/
theorem prefix_certified_gaps_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b=a+ys.length+t) (i : Nat) (hi : i ≤ t)
    (R : Finset Nat) (hR : R ⊆ Finset.range i)
    (hgap : ∀ k ∈ R, ∃ h : k+1 < (a::ys).length,
        (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1) :
    (t+1-i)*R.card ≤ ∑ j : Fin (a::ys).length,
      (sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]:Nat) := by
  classical
  let f : Nat → Nat := fun k=>if ∃ h : k+1 < (a::ys).length,
        (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1 then 1 else 0
  have hsum : R.card ≤ ∑ k ∈ Finset.range i, f k := by
    calc
      R.card = ∑ k ∈ R, (1:Nat) := by simp
      _ ≤ ∑ k ∈ R, f k := Finset.sum_le_sum (fun k hk=>by unfold f; rw [if_pos (hgap k hk)])
      _ ≤ _ := Finset.sum_le_sum_of_subset hR
  have hcount := prefix_unit_gap_count a b ys hg t ht hr i hi
  change (∑ k ∈ Finset.range i, f k)=_ at hcount
  rw [hcount] at hsum
  let j : Fin (a::ys).length := ⟨i,by simp;omega⟩
  have hrect := displacement_rectangle_budget a b ys hg t ht hr j
  have hj : sizeExtreme false a b (a::ys).length j.val = a+2*i := by
    simp [j,sizeExtreme]
    omega
  rw [hj] at hrect
  change (max i t+1-min i t)*(a+2*i-(a::ys)[i]'(by simp;omega)) ≤ _ at hrect
  rw [max_eq_right hi,min_eq_left hi] at hrect
  exact (Nat.mul_le_mul_left _ hsum).trans hrect
#print axioms prefix_unit_gap_count
#print axioms prefix_certified_gaps_budget
end Erdos287
