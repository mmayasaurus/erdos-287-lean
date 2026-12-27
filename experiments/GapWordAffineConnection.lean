import GapWordAffine
import Mathlib.Algebra.BigOperators.ModEq
open scoped BigOperators
namespace Erdos287

/-- The mass modulo g is determined solely by the counts, provided
each adjacent pair within the segment agrees modulo g. Bubble all
unit steps left using a recursive insertion of the next unit step. -/
theorem gap_word_move_one (w : ℕ→ℤ) (g : ℤ) (a : ℕ) (ys : List ℕ)
    (h : ∀ n, a+1≤n → n+1≤a+2*ys.length+1 →
        w n ≡ w (n+1) [ZMOD g])
    (hy : ∀ n∈ys, n=1 ∨ n=2) :
    gapWordWeight w a (ys++[1]) ≡ gapWordWeight w a (1::ys) [ZMOD g] := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    have hys : ∀ n∈ys,n=1∨n=2 := fun n hn => hy n (by simp [hn])
    have hy0 := hy y (by simp)
    have hi := ih (a+y) (fun n hn hn' => h n (by omega) (by simp at *;omega)) hys
    simp only [List.cons_append,gapWordWeight] at hi ⊢
    have hc := Int.ModEq.add (Int.ModEq.refl (w (a+y))) hi
    rcases hy0 with rfl|rfl
    · simpa [gapWordWeight] using hc
    · have hh := h (a+1) (by omega) (by simp;omega)
      have htail : a+2+1=a+1+2 := by omega
      rw [htail] at hc
      have hd := Int.ModEq.add hh (Int.ModEq.refl (w (a+1+2)+gapWordWeight w (a+1+2) ys))
      exact hc.trans (by simpa [add_assoc] using hd.symm)

#print axioms gap_word_move_one
end Erdos287
