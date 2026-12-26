import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- The exact target restricts the reduced denominator of each row
    to the gcd of its own grid and the grid of the target plus all
    other rows. -/
theorem row_shared_grid (x y t:ℚ) (C D B:ℕ)
    (h:x+y=t) (hx:x.den∣C) (hy:y.den∣D) (ht:t.den∣B) :
    x.den∣Nat.gcd C (Nat.lcm B D) := by
  apply Nat.dvd_gcd hx
  have he : x=t-y := by linarith
  rw [he]
  exact (Rat.sub_den_dvd_lcm t y).trans (Nat.lcm_dvd
    (ht.trans (Nat.dvd_lcm_left _ _)) (hy.trans (Nat.dvd_lcm_right _ _)))

/-- Nonzero rational mass cannot be smaller than the inverse of a
    positive integer grid containing its reduced denominator. -/
theorem nonzero_rational_grid_lower (x:ℚ) (D:ℕ)
    (hD:0<D) (hd:x.den∣D) (hx:x≠0) :
    1/(D:ℚ)≤|x| := by
  have hden : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
  have hdenD : (x.den:ℚ)≤D := by exact_mod_cast Nat.le_of_dvd hD hd
  have hn : x.num≠0 := by
    intro hz
    apply hx
    rw [←Rat.num_div_den x,hz]
    norm_num
  have hnum : (1:ℚ)≤|(x.num:ℚ)| := by
    have h : (1:ℤ)≤|x.num| := by
      rw [le_abs]
      omega
    exact_mod_cast h
  have he : |x|=|(x.num:ℚ)|/(x.den:ℚ) := by
    calc
      |x| = |(x.num:ℚ)/(x.den:ℚ)| := congrArg abs (Rat.num_div_den x).symm
      _ = _ := by rw [abs_div,abs_of_nonneg hden.le]
  rw [he]
  calc
    _≤1/(x.den:ℚ) := by
      exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) hden).2 hdenD
    _≤_ := div_le_div_of_nonneg_right hnum hden.le

/-- A row with sufficiently small mass on its shared grid is exactly
    neutral, regardless of its unreduced private cofactor grid. -/
theorem shared_grid_forces_zero (x y t:ℚ) (C D B a k:ℕ)
    (h:x+y=t) (hx:x.den∣C) (hy:y.den∣D) (ht:t.den∣B)
    (hgrid:0<Nat.gcd C (Nat.lcm B D)) (ha:0<a)
    (hm:|x|≤(k:ℚ)/a)
    (hsmall:k*Nat.gcd C (Nat.lcm B D)<a) :
    x=0 := by
  by_contra hne
  have hl := nonzero_rational_grid_lower x _ hgrid (row_shared_grid x y t C D B h hx hy ht) hne
  have hmass : (k:ℚ)/a<1/((Nat.gcd C (Nat.lcm B D):ℕ):ℚ) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    exact_mod_cast (by simpa using hsmall : k*Nat.gcd C (Nat.lcm B D)<1*a)
  exact (not_lt_of_ge (hl.trans hm)) hmass

#print axioms row_shared_grid
#print axioms nonzero_rational_grid_lower
#print axioms shared_grid_forces_zero
end Erdos287
