module

public import FourthSquareFinal
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def fifthSquareP : Nat := 1687029116 * 2^1715 + 1
def fifthSquareZ : Nat := fifthSquareP^2
def fifthSquareQ : Nat := (fifthSquareZ+1)/2
def fifthSquareU : Nat := 8*fifthSquareZ/3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fifthSquareOverlap : fifthSquareZ + 1 ≤ fourthSquareU := by decide +kernel
theorem fifthSquarePair (xs : List Nat)
    (hp : fifthSquareP.Prime) (hq : fifthSquareQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ fifthSquareU) :
      fifthSquareZ ∉ xs ∧ fifthSquareZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue fifthSquareP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [fifthSquareZ] using h
  · have h := absent_of_initial_cofactor_residue fifthSquareQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : fifthSquareQ^1*2 = fifthSquareZ+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms fifthSquarePair
end Erdos287
