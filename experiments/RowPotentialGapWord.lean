import GapWordAffineExact
import RowPotentialGrid
open scoped BigOperators
namespace Erdos287

theorem gap_word_weight_sub (w p:ℕ→ℤ) (a:ℕ) (xs:List ℕ) :
    gapWordWeight (fun n=>w n-p n) a xs=
      gapWordWeight w a xs-gapWordWeight p a xs := by
  induction xs generalizing a with
  | nil => simp [gapWordWeight]
  | cons d ds ih =>
    simp only [gapWordWeight,ih]
    ring

/-- Full fixed-count gap-word transfer of the row-count potential.
P can be chosen as the potential of the prime-row label at each site.
The potential sum is thereby the linear functional of row counts. -/
theorem fixed_gap_word_row_potential (U H a:ℕ) (W P:ℕ→ℤ) (G:ℤ)
    (xs ys:List ℕ) (hx:fixedGapWord U H xs) (hy:fixedGapWord U H ys)
    (h : ∀ d,a+1≤d→d+1<a+U+2*H→G∣W (d+1)-W d-(P (d+1)-P d)) :
    G∣gapWordWeight W a ys-gapWordWeight W a xs-
      (gapWordWeight P a ys-gapWordWeight P a xs) := by
  have hh:=gap_word_perm_modEq (fun n=>W n-P n) G a xs ys
    (fixed_gap_word_perm U H xs ys hx hy) hx.2.2
    (by
      rw [fixed_gap_word_sum U H xs hx]
      intro d hd hd2
      rw [Int.modEq_iff_dvd]
      convert h d hd (by omega) using 1 <;> ring)
  rw [Int.modEq_iff_dvd,gap_word_weight_sub,gap_word_weight_sub] at hh
  convert hh using 1 <;> ring
#print axioms gap_word_weight_sub
#print axioms fixed_gap_word_row_potential
end Erdos287
