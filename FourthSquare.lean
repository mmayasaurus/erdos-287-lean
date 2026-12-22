module

public import ThirdSquareFinal
public import GapRangeSecant
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287
def fourthSquareP : Nat := 2067434167 * 2^1714 + 1
def fourthSquareZ : Nat := fourthSquareP^2
def fourthSquareQ : Nat := (fourthSquareZ+1)/2
def fourthSquareU : Nat := 8*fourthSquareZ/3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fourthSquareOverlap : fourthSquareZ + 1 ≤ thirdSquareU := by decide +kernel
theorem fourthSquarePair (xs : List Nat)
    (hp : fourthSquareP.Prime) (hq : fourthSquareQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ fourthSquareU) :
      fourthSquareZ ∉ xs ∧ fourthSquareZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue fourthSquareP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [fourthSquareZ] using h
  · have h := absent_of_initial_cofactor_residue fourthSquareQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : fourthSquareQ^1*2 = fourthSquareZ+1 := by decide +kernel
    rw [e] at h
    exact h
#print axioms fourthSquarePair
end Erdos287
