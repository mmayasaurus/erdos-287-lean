module

public import CandidateRecovery
public import CofactorCoverage
public import BridgeCore
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def recovery2Z : Nat := recovery2P^2
def recovery2U : Nat := 8*recovery2Z/3
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem recovery2Pair (xs : List Nat)
    (hp : recovery2P.Prime) (hq : recovery2Q.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ recovery2U) :
      recovery2Z ∉ xs ∧ recovery2Z+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue recovery2P 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [recovery2Z] using h
  · have h := absent_of_initial_cofactor_residue recovery2Q 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : recovery2Q^1*2 = recovery2Z+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms recovery2Pair
end Erdos287
