module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- For fixed cardinality, the lower extremizing path takes all
double gaps first. Its turning point determines the entire path:
if that one denominator matches the extremum, every denominator does. -/
theorem min_pivot_rigid (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t≤ys.length) (hrel : b=a+ys.length+t)
    (hpiv : (a::ys)[t]'(by simp;omega)=a+2*t) :
    ∀ i : Fin (a::ys).length, (a::ys)[i.val]=sizeExtreme false a b (a::ys).length i.val := by
  intro i
  have hi : i.val≤ys.length := by have := i.isLt; simp at this; omega
  have h1 := gap_index_distance (a::ys) hg 0 i.val (by omega) i.isLt
  have h2 := gap_index_distance (a::ys) hg i.val ys.length (by omega) (by simp)
  have hl : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  rw [hl] at h2
  simp only [List.getElem_cons_zero] at h1
  by_cases h : i.val≤t
  · have h3 := gap_index_distance (a::ys) hg i.val t h (by simp;omega)
    rw [hpiv] at h3
    simp [sizeExtreme]
    omega
  · have h3 := gap_index_distance (a::ys) hg t i.val (by omega) i.isLt
    rw [hpiv] at h3
    simp [sizeExtreme]
    omega

/-- The upper extremizer is likewise rigid at the point where its
unit gaps switch to double gaps. -/
theorem max_pivot_rigid (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t≤ys.length) (hrel : b+t=a+2*ys.length)
    (hpiv : (a::ys)[t]'(by simp;omega)=a+t) :
    ∀ i : Fin (a::ys).length, (a::ys)[i.val]=sizeExtreme true a b (a::ys).length i.val := by
  intro i
  have hi : i.val≤ys.length := by have := i.isLt; simp at this; omega
  have h1 := gap_index_distance (a::ys) hg 0 i.val (by omega) i.isLt
  have h2 := gap_index_distance (a::ys) hg i.val ys.length (by omega) (by simp)
  have hl : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  rw [hl] at h2
  simp only [List.getElem_cons_zero] at h1
  by_cases h : i.val≤t
  · have h3 := gap_index_distance (a::ys) hg i.val t h (by simp;omega)
    rw [hpiv] at h3
    simp [sizeExtreme]
    omega
  · have h3 := gap_index_distance (a::ys) hg t i.val (by omega) i.isLt
    rw [hpiv] at h3
    simp [sizeExtreme]
    omega
#print axioms min_pivot_rigid
#print axioms max_pivot_rigid
end Erdos287
