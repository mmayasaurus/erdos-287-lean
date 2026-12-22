module

public import Recovery4Primes
public import CofactorCoverage
public import BridgeCore
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def recovery4Z : Nat := recovery4P^2
def recovery4U : Nat := 8*recovery4Z/3
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem recovery4Pair (xs : List Nat)
    (hp : recovery4P.Prime) (hq : recovery4Q.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ recovery4U) :
      recovery4Z ∉ xs ∧ recovery4Z+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue recovery4P 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [recovery4Z] using h
  · have h := absent_of_initial_cofactor_residue recovery4Q 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : recovery4Q^1*2 = recovery4Z+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms recovery4Pair
end Erdos287
