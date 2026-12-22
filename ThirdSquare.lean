module

public import SuccessorSquareFinal
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def thirdSquareP : Nat := 2535064260 * 2^1713 + 1
def thirdSquareZ : Nat := thirdSquareP^2
def thirdSquareQ : Nat := (thirdSquareZ+1)/2
def thirdSquareU : Nat := 8*thirdSquareZ/3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem thirdSquareOverlap : thirdSquareZ + 1 ≤ successorSquareU := by decide +kernel
theorem thirdSquarePair (xs : List Nat)
    (hp : thirdSquareP.Prime) (hq : thirdSquareQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ thirdSquareU) :
      thirdSquareZ ∉ xs ∧ thirdSquareZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue thirdSquareP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [thirdSquareZ] using h
  · have h := absent_of_initial_cofactor_residue thirdSquareQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : thirdSquareQ^1*2 = thirdSquareZ+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms thirdSquarePair
end Erdos287
