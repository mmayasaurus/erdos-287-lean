import GapWordListTransfer
open scoped BigOperators
namespace Erdos287

/-- For consecutive denominators, a modulus dividing their cleared
mass difference divides BOTH cleared masses. Indeed d*w(d) =
(d+1)*w(d+1)=D. The difference generates these masses by
multiplication by d and d+1. -/
theorem adjacent_cleared_divisibility (w : ℕ→ℤ) (D g : ℤ) (d : ℕ)
    (h1 : (d:ℤ)*w d=D) (h2 : ((d+1:ℕ):ℤ)*w (d+1)=D) :
    (w d ≡ w (d+1) [ZMOD g]) ↔ g∣w d ∧ g∣w (d+1) := by
  rw [Int.modEq_iff_dvd]
  constructor
  · intro hh
    have hA : w d= -((d:ℤ)+1)*(w (d+1)-w d) := by push_cast at h2; nlinarith
    have hB : w (d+1)= -(d:ℤ)*(w (d+1)-w d) := by push_cast at h2; nlinarith
    exact ⟨hA ▸ dvd_mul_of_dvd_right hh _,hB ▸ dvd_mul_of_dvd_right hh _⟩
  · rintro ⟨h1,h2⟩
    exact dvd_sub h2 h1

/-- All interior weights are constrained by adjacent differences
when every interior pair is reachable (nontrivial surplus count).
This proves that ordinary affine residues give no extra power here
over the modulus of unconstrained individual optional sites. -/
theorem full_interior_difference_iff (w : ℕ→ℤ) (D g : ℤ) (a b : ℕ)
    (hb : a+3≤b)
    (hw : ∀ d, a<d → d<b → (d:ℤ)*w d=D) :
    (∀ d, a+1≤d → d+1<b → w d ≡ w (d+1) [ZMOD g]) ↔
    (∀ d, a<d → d<b → g∣w d) := by
  constructor
  · intro hh d hd hdb
    by_cases hn : d+1<b
    · exact ((adjacent_cleared_divisibility w D g d (hw d hd hdb)
        (hw (d+1) (by omega) hn)).mp (hh d (by omega) hn)).1
    · have hp : d-1+1=d := by omega
      have hm := (adjacent_cleared_divisibility w D g (d-1) (hw (d-1) (by omega) (by omega))
        (by rw [hp];exact hw d hd hdb)).mp (hh (d-1) (by omega) (by omega))
      simpa only [hp] using hm.2
  · intro hh d hd hdb
    exact (adjacent_cleared_divisibility w D g d (hw d (by omega) (by omega))
      (hw (d+1) (by omega) hdb)).mpr ⟨hh d (by omega) (by omega),hh (d+1) (by omega) hdb⟩

theorem surplus_affine_collapse (U H a : ℕ) (w : ℕ→ℤ) (D g : ℤ)
    (hU : 2≤U) (hH : 1≤H)
    (hw : ∀ d, a<d → d<a+U+2*H → (d:ℤ)*w d=D) :
    (∀ xs ys,fixedGapWord U H xs → fixedGapWord U H ys →
      gapWordWeight w a xs ≡ gapWordWeight w a ys [ZMOD g]) ↔
    (∀ d, a<d → d<a+U+2*H → g∣w d) := by
  rw [fixed_gap_word_modulus_iff _ _ _ _ _ hU hH]
  exact full_interior_difference_iff w D g a (a+U+2*H) (by omega) hw

#print axioms surplus_affine_collapse
end Erdos287
