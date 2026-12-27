module
public import AnchorSizeEnvelope
public import Mathlib.Algebra.BigOperators.ModEq
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- An odd-width minimum-count gap-two path differs from its alternating
baseline at each interior index by at most one adjacent choice. -/
theorem odd_min_count_index (a k : Nat) (ys : List Nat)
    (hlen : ys.length = k+1) (hg : smallGaps (a::ys))
    (hend : (a::ys).getLast (by simp)=a+2*k+1)
    (i : Fin (a::ys).length) (hi : 0 < i.val) :
    (a::ys)[i.val] = a+2*i.val-1 ∨
    (a::ys)[i.val] = a+2*i.val := by
  have hfirst := gap_index_distance (a::ys) hg 0 i.val (by omega) i.isLt
  have hlast := gap_index_distance (a::ys) hg i.val ((a::ys).length-1)
    (by have := i.isLt; omega) (by simp)
  rw [List.getElem_length_sub_one_eq_getLast (by simp),hend] at hlast
  have hz : (a::ys)[0]'(by simp)=a := rfl
  rw [hz, Nat.sub_zero] at hfirst
  have hh := i.isLt
  simp only [List.length_cons] at hlast hh
  omega

/-- No enumeration of the minimum-count masks is required. If all
adjacent interior switch pairs agree modulo g, every path at the
minimum count has the same cleared integer mass modulo g. -/
theorem odd_min_count_affine (a k : Nat) (ys : List Nat)
    (hlen : ys.length = k+1) (hg : smallGaps (a::ys))
    (hend : (a::ys).getLast (by simp)=a+2*k+1)
    (w : Nat → ℤ) (g : ℤ)
    (hstride : ∀ j : Nat, 1 ≤ j → j ≤ k →
      w (a+2*j-1) ≡ w (a+2*j) [ZMOD g]) :
    (∑ i : Fin k, w ((a::ys)[i.val+1]'(by simp; have := i.isLt; omega))) ≡
      (∑ i : Fin k, w (a+2*(i.val+1)-1)) [ZMOD g] := by
  apply Int.ModEq.sum
  intro i _
  let j : Fin (a::ys).length := ⟨i.val+1,by simp; have := i.isLt; omega⟩
  have hj := odd_min_count_index a k ys hlen hg hend j (by simp [j])
  change (w ((a::ys)[i.val+1]'(by simp; have := i.isLt; omega)) ≡
    w (a+2*(i.val+1)-1) [ZMOD g])
  dsimp [j] at hj
  simp only [List.getElem_cons_succ]
  rcases hj with he|he
  · rw [he]
  · rw [he]
    exact (hstride (i.val+1) (by omega) (by have := i.isLt; omega)).symm

/-- An even-width minimum-count path is uniquely alternating. -/
theorem even_min_count_index (a k : Nat) (ys : List Nat)
    (hlen : ys.length = k) (hg : smallGaps (a::ys))
    (hend : (a::ys).getLast (by simp)=a+2*k)
    (i : Fin (a::ys).length) :
    (a::ys)[i.val] = a+2*i.val := by
  have hfirst := gap_index_distance (a::ys) hg 0 i.val (by omega) i.isLt
  have hlast := gap_index_distance (a::ys) hg i.val ((a::ys).length-1)
    (by have := i.isLt; omega) (by simp)
  rw [List.getElem_length_sub_one_eq_getLast (by simp),hend] at hlast
  have hz : (a::ys)[0]'(by simp)=a := rfl
  rw [hz, Nat.sub_zero] at hfirst
  have hh := i.isLt
  simp only [List.length_cons] at hlast hh
  omega

#print axioms even_min_count_index
#print axioms odd_min_count_index
#print axioms odd_min_count_affine
end Erdos287
