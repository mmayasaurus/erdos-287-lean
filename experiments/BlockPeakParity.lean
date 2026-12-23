module
public import PartitionPeak
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287
/-- The prime-power height of a sum of two reduced fractions
equals the larger level if the two levels differ. -/
theorem gcd_unique_prime_level (p d e n m : ℕ) (hp : p.Prime)
    (hd : p∣d) (he : ¬p∣e) (hn : ¬p∣n) :
    ¬p∣n*e+m*d := by
  have h1 := hp.not_dvd_mul hn he
  have h2 : p∣m*d := dvd_mul_of_dvd_right hd _
  exact fun h => h1 ((Nat.dvd_add_iff_left h2).mpr h)

#print axioms gcd_unique_prime_level
end Erdos287
