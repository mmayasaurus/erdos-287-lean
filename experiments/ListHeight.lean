module
public import TripleHeight
@[expose] public section
namespace Erdos287

/-- The common factor of one term and the cleared numerator is
controlled by the pairwise gcds with its other denominators. -/
theorem gcd_denom_dvd_pairwise (a : ℕ) (xs : List ℕ) :
    Nat.gcd a (denom xs) ∣ (xs.map (Nat.gcd a)).prod := by
  induction xs with
  | nil => simp [denom]
  | cons b ys ih =>
    simp only [denom,List.map_cons,List.prod_cons]
    exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
      (Nat.mul_dvd_mul (dvd_refl _) ih)

theorem gcd_numer_cons_dvd_pairwise (a : ℕ) (xs : List ℕ) :
    Nat.gcd a (numer (a::xs)) ∣ (xs.map (Nat.gcd a)).prod := by
  have h : Nat.gcd a (numer (a::xs)) ∣ denom xs := by
    have hd := Nat.gcd_dvd_right a (numer (a::xs))
    change a.gcd (numer (a::xs)) ∣ denom xs+a*numer xs at hd
    exact (Nat.dvd_add_iff_left (show a.gcd (numer (a::xs)) ∣ a*numer xs from
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr hd
  exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h) (gcd_denom_dvd_pairwise a xs)

/-- Splitting a denominator product gives a reusable divisibility bound. -/
theorem gcd_denom_mul_dvd (xs : List ℕ) (N : ℕ) :
    Nat.gcd (denom xs) N ∣ (xs.map (fun a => Nat.gcd a N)).prod := by
  induction xs with
  | nil => simp [denom]
  | cons a xs ih =>
    simp only [denom,List.map_cons,List.prod_cons]
    rw [Nat.gcd_comm (a*denom xs) N, Nat.gcd_comm a N]
    exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (Nat.mul_dvd_mul (dvd_refl _) (by rwa [Nat.gcd_comm]))

#print axioms gcd_denom_dvd_pairwise
#print axioms gcd_numer_cons_dvd_pairwise
#print axioms gcd_denom_mul_dvd
end Erdos287
