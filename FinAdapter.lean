module

public import Window

@[expose] public section

namespace Erdos287

theorem smallGaps_next (xs : List Nat) (h : smallGaps xs) (i : Nat)
    (hi : i+1 < xs.length) :
    xs[i+1] ≤ xs[i]'(by omega) + 2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tail ih =>
    cases tail with
    | nil => simp at hi
    | cons b ys =>
      obtain ⟨_, hb, ht⟩ := h
      cases i with
      | zero => exact hb
      | succ i =>
        have hi' : i+1 < (b::ys).length := by simp at hi ⊢; omega
        simpa using ih ht i hi'

theorem strictMono_get_of_smallGaps (xs : List Nat) (h : smallGaps xs)
    {i j : Fin xs.length} (hij : i < j) : xs.get i < xs.get j :=
  List.pairwise_iff_getElem.mp (smallGaps_ordered xs h) i j i.isLt j.isLt hij

theorem last_is_max_of_smallGaps (xs : List Nat) (n : Nat)
    (hs : smallGaps xs) (hl : 0 < xs.length) (hm : xs.max? = some n) :
    xs[xs.length-1]'(by omega) = n := by
  obtain ⟨hmem, hle⟩ := List.max?_eq_some_iff.mp hm
  have hLast : xs[xs.length-1]'(by omega) ∈ xs := List.getElem_mem (by omega)
  have h1 := hle _ hLast
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hmem
  by_cases he : i = xs.length-1
  · subst i
    exact heq
  · have lt : i < xs.length-1 := by omega
    have ht := List.pairwise_iff_getElem.mp (smallGaps_ordered xs hs) i (xs.length-1) hi
      (by omega) lt
    omega

theorem ofFn_get_eq_list {α : Type} (xs : List α) : List.ofFn xs.get = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

end Erdos287
