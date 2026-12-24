module
public import AnchorMaxDisplacementRectangle
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- A suffix has exactly its maximum possible span less one per unit gap. -/
theorem suffix_unit_gap_count (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (k : Nat) (hk : k ≤ ys.length) :
    ∑ j  ∈  Finset.Ico (ys.length-k) ys.length,
      (if ∃ h : j+1 < (a::ys).length,
          (a::ys)[j+1]'h=(a::ys)[j]'(by omega)+1 then 1 else 0)
      = (a::ys)[ys.length-k]'(by simp)+2*k-b := by
  classical
  let f : Nat → Nat := fun j=>if ∃ h : j+1 < (a::ys).length,
          (a::ys)[j+1]'h=(a::ys)[j]'(by omega)+1 then 1 else 0
  have hl : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have haux (i j : Nat) (hij : i ≤ j) (hj : j ≤ ys.length) :
      (∑ k  ∈  Finset.Ico i j, f k)=(a::ys)[i]'(by simp;omega)+2*(j-i)-(a::ys)[j]'(by simp;omega) := by
    induction j with
    | zero =>
      have h0 : i=0 := by omega
      subst i
      simp
    | succ j ih =>
      by_cases h : i=j+1
      · subst i
        simp
      · have hij' : i ≤ j := by omega
        have ih' := ih hij' (by omega)
        have hset : Finset.Ico i (j+1)=insert j (Finset.Ico i j) := by
          ext k
          simp only [Finset.mem_Ico,Finset.mem_insert]
          omega
        rw [hset,Finset.sum_insert (by simp),ih']
        have hj' : j+1<(a::ys).length := by simp;omega
        have hg' := smallGaps_next (a::ys) hg j hj'
        have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered _ hg) j (j+1) (by omega) hj' (by omega)
        have hd := gap_index_distance (a::ys) hg i j hij' (by simp;omega)
        by_cases hgap : (a::ys)[j+1]'hj'=(a::ys)[j]'(by omega)+1
        · have hh : ∃ h : j+1<(a::ys).length, (a::ys)[j+1]'h=(a::ys)[j]'(by omega)+1 := ⟨hj',hgap⟩
          unfold f
          rw [if_pos hh]
          omega
        · have hh : ¬∃ h : j+1<(a::ys).length, (a::ys)[j+1]'h=(a::ys)[j]'(by omega)+1 := fun ⟨_,he⟩=>hgap he
          unfold f
          rw [if_neg hh]
          omega
  have hh := haux (ys.length-k) ys.length (by omega) le_rfl
  rw [hl,show ys.length-(ys.length-k)=k by omega] at hh
  simpa only [f] using hh

/-- For suffix indices j≥t, the maximum-mass deficit counts the unit gaps
on the remaining path, giving a rectangular lower bound. -/
theorem max_suffix_certified_gaps_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b+t=a+2*ys.length)
    (i : Nat) (hi : t ≤ i) (hin : i ≤ ys.length)
    (R : Finset Nat) (hR : R ⊆ Finset.Ico i ys.length)
    (hgap : ∀ k  ∈  R, ∃ h : k+1 < (a::ys).length,
       (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1) :
    (i+1-t)*R.card  ≤  ∑ j : Fin (a::ys).length,
      ((a::ys)[j.val]-sizeExtreme true a b (a::ys).length j.val:Nat) := by
  classical
  let f : Nat → Nat := fun k=>if ∃ h : k+1 < (a::ys).length,
       (a::ys)[k+1]'h=(a::ys)[k]'(by omega)+1 then 1 else 0
  have hsum : R.card  ≤  ∑ k  ∈  Finset.Ico i ys.length, f k := by
    calc
      R.card = ∑ k  ∈  R, (1:Nat) := by simp
      _  ≤  ∑ k  ∈  R, f k := Finset.sum_le_sum (fun k hk=>by unfold f; rw [if_pos (hgap k hk)])
      _  ≤  _ := Finset.sum_le_sum_of_subset hR
  have hcount := suffix_unit_gap_count a b ys hg hm (ys.length-i) (by omega)
  have hi' : ys.length-(ys.length-i)=i := by omega
  -- Dependent index arithmetic must simplify via omega / simp only [hi'].
  simp only [hi'] at hcount
  change (∑ k  ∈  Finset.Ico i ys.length, f k)=_ at hcount
  rw [hcount] at hsum
  let j : Fin (a::ys).length := ⟨i,by simp;omega⟩
  have hrect := max_displacement_rectangle_budget a b ys hg t ht hr j
  have hj : sizeExtreme true a b (a::ys).length j.val = b-2*(ys.length-i) := by
    simp [j,sizeExtreme]
    omega
  rw [hj] at hrect
  change (max i t+1-min i t)*((a::ys)[i]'(by simp;omega)-(b-2*(ys.length-i)))  ≤  _ at hrect
  rw [max_eq_left hi,min_eq_right hi] at hrect
  have hs : R.card  ≤  (a::ys)[i]'(by simp;omega)-(b-2*(ys.length-i)) := by
    have hpos : 2*(ys.length-i)  ≤  b := by omega
    omega
  exact (Nat.mul_le_mul_left _ hs).trans hrect
end Erdos287

#print axioms Erdos287.suffix_unit_gap_count
#print axioms Erdos287.max_suffix_certified_gaps_budget
