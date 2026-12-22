module

public import CandidateRecovery
public import CofactorCoverage
public import BridgeCore
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def recovery1Z : Nat := recovery1P^2
def recovery1U : Nat := 8*recovery1Z/3
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem recovery1Pair (xs : List Nat)
    (hp : recovery1P.Prime) (hq : recovery1Q.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ recovery1U) :
      recovery1Z ∉ xs ∧ recovery1Z+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue recovery1P 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [recovery1Z] using h
  · have h := absent_of_initial_cofactor_residue recovery1Q 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : recovery1Q^1*2 = recovery1Z+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms recovery1Pair
end Erdos287
