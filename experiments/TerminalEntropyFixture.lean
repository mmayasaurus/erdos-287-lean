import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- A narrow cofactor band can give a strictly smaller exact
exceptional set than the full row, without changing the prime
range. The fixture uses ordinary prime band 101..199. -/
def narrowPool : Finset ℕ := Finset.Icc 5 7
def fullPool7 : Finset ℕ := Finset.Icc 1 7
def primeBand101 : Finset ℕ := (Finset.Icc 101 199).filter Nat.Prime
theorem narrow_pool_exceptions :
    (possibleBadPrimes primeBand101 (numeratorValues narrowPool 420)).card=1 ∧
      (possibleBadPrimes primeBand101 (numeratorValues fullPool7 420)).card=6 := by
  decide +kernel

#print axioms narrow_pool_exceptions
end Erdos287
