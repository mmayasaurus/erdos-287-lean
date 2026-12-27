import GapWordAffine
open scoped BigOperators
namespace Erdos287

/-- Arbitrary gap words with the same multiset have equal mass residue
when each interior adjacent swap has zero residue. -/
theorem gap_word_perm_modEq (w : ℕ→ℤ) (g : ℤ) (a : ℕ)
    (xs ys : List ℕ) (hp : xs.Perm ys)
    (hx : ∀ n∈xs,n=1∨n=2)
    (hs : ∀ d, a+1≤d → d+1<a+xs.sum → w d ≡ w (d+1) [ZMOD g]) :
    gapWordWeight w a xs ≡ gapWordWeight w a ys [ZMOD g] := by
  induction hp generalizing a with
  | nil => rfl
  | cons x hp ih =>
    have hxs := hx x (by simp)
    have hr := ih (a+x) (fun n hn=>hx n (by simp [hn])) (fun d hd he=>hs d (by omega) (by simp at *; omega))
    exact (Int.ModEq.refl (w (a+x))).add hr
  | swap x y zs =>
    have hx' := hx x (by simp)
    have hy' := hx y (by simp)
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
    · rfl
    · have hh := hs (a+1) (by omega) (by simp;omega)
      simp only [gapWordWeight]
      have he : a+1+2=a+2+1 := by omega
      rw [he]
      simpa [Nat.add_assoc] using hh.symm.add (Int.ModEq.refl (w (a+2+1)+gapWordWeight w (a+2+1) zs))
    · have hh := hs (a+1) (by omega) (by simp;omega)
      simp only [gapWordWeight]
      have he : a+1+2=a+2+1 := by omega
      rw [he]
      simpa [Nat.add_assoc] using hh.add (Int.ModEq.refl (w (a+2+1)+gapWordWeight w (a+2+1) zs))
    · rfl
  | trans p q i1 i2 =>
    have hm : ∀ n ∈ _, n=1∨n=2 := fun n hn => hx n (p.mem_iff.mpr hn)
    exact (i1 a hx hs).trans (i2 a hm (by rw [←p.sum_eq];exact hs))

#print axioms gap_word_perm_modEq
end Erdos287
