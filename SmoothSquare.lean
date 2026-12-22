module

public import FrontierBatch55
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def smoothSquareP : Nat := 15247740255 * 2^1709 + 1
def smoothSquareZ : Nat := smoothSquareP^2
def smoothSquareQ : Nat := (smoothSquareZ+1)/2
def smoothSquareU : Nat := 8*smoothSquareZ/3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem smoothSquareOverlap : smoothSquareZ + 1 ≤ next55End := by decide +kernel
theorem smoothSquarePair (xs : List Nat)
    (hp : smoothSquareP.Prime) (hq : smoothSquareQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ smoothSquareU) :
      smoothSquareZ ∉ xs ∧ smoothSquareZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue smoothSquareP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [smoothSquareZ] using h
  · have h := absent_of_initial_cofactor_residue smoothSquareQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : smoothSquareQ^1*2 = smoothSquareZ+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms smoothSquarePair
end Erdos287
