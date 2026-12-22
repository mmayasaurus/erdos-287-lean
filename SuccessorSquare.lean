module

public import SmoothSquareFinal
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def successorSquareP : Nat := 1554040070 * 2^1713 + 1
def successorSquareZ : Nat := successorSquareP^2
def successorSquareQ : Nat := (successorSquareZ+1)/2
def successorSquareU : Nat := 8*successorSquareZ/3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem successorSquareOverlap : successorSquareZ + 1 ≤ smoothSquareU := by decide +kernel
theorem successorSquarePair (xs : List Nat)
    (hp : successorSquareP.Prime) (hq : successorSquareQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ successorSquareU) :
      successorSquareZ ∉ xs ∧ successorSquareZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue successorSquareP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [successorSquareZ] using h
  · have h := absent_of_initial_cofactor_residue successorSquareQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : successorSquareQ^1*2 = successorSquareZ+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms successorSquarePair
end Erdos287
