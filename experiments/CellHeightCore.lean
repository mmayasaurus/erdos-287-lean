module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- For two denominators, the common factor is bounded by their span,
so their lcm is at least their product divided by that span. -/
theorem two_lcm_height (a b D : ℕ) (_ha : 0<a) (hab : a<b)
    (hspan : b-a≤D) :
    a*b ≤ D*(a.lcm b) := by
  have hg : Nat.gcd a b≤D := by
    have hdiv : Nat.gcd a b ∣ b-a :=
      Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
    exact (Nat.le_of_dvd (by omega) hdiv).trans hspan
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_right _ hg

/-- Multiplication of a new denominator into the lcm loses only
its gcd with the already aggregated lcm. -/
theorem lcm_height_step (L a G : ℕ) (hG : Nat.gcd L a≤G) :
    L*a ≤ G*(L.lcm a) := by
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_right _ hG

/-- A new denominator's gcd with the lcm of old denominators
divides its product of pairwise gcds. -/
theorem gcd_lcm_list_bound (a : ℕ) (L : List ℕ) :
    Nat.gcd a (L.foldr Nat.lcm 1) ∣ (L.map (Nat.gcd a)).prod := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldr_cons,List.map_cons,List.prod_cons]
    have hdiv : Nat.lcm b (L.foldr Nat.lcm 1) ∣ b*(L.foldr Nat.lcm 1) := by
      exact ⟨Nat.gcd b (L.foldr Nat.lcm 1), by rw [Nat.mul_comm (Nat.lcm b (L.foldr Nat.lcm 1)), Nat.gcd_mul_lcm]⟩
    have hmono : Nat.gcd a (Nat.lcm b (L.foldr Nat.lcm 1)) ∣
        Nat.gcd a (b*(L.foldr Nat.lcm 1)) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdiv)
    exact Nat.dvd_trans hmono (Nat.dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (Nat.mul_dvd_mul (dvd_refl _) ih))

#print axioms gcd_lcm_list_bound
#print axioms two_lcm_height
#print axioms lcm_height_step
end Erdos287
