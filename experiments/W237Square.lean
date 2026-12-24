module
public import W236
public import CompanionSquare
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w237SquareP : Nat := 3049888091
def w237SquareH : Nat := w237SquareP^347
def w237SquareN : Nat := 4*w237SquareH
def w237SquareQ : Nat := w237SquareN-1
def w237SquareU : Nat := 13590*(w237SquareQ/5000)
private theorem w237SquareBasePrime2 : Nat.Prime 2 := by norm_num
private theorem w237SquareBasePrime5 : Nat.Prime 5 := by norm_num
private theorem w237SquareBasePrime23 : Nat.Prime 23 := by norm_num
private theorem w237SquareBasePrime43 : Nat.Prime 43 := by norm_num
private theorem w237SquareBasePrime359 : Nat.Prime 359 := by norm_num
private theorem w237SquareBasePrime859 : Nat.Prime 859 := by norm_num
private theorem w237SquareBasePrime3049888091 : Nat.Prime 3049888091 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(23,1),(43,1),(359,1),(859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w237SquareBasePrime2 | exact w237SquareBasePrime5 | exact w237SquareBasePrime23 | exact w237SquareBasePrime43 | exact w237SquareBasePrime359 | exact w237SquareBasePrime859
  · decide +kernel
theorem w237SquarePrimeP : w237SquareP.Prime := w237SquareBasePrime3049888091
theorem w237SquarePrimeQ : w237SquareQ.Prime :=
  companion_square_pocklington w237SquareP 347 w237SquareQ w237SquareN 3 10936 w237SquarePrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w237SquareWindow : intervalExcluded (w237SquareQ+1) w237SquareU :=
  prime_power_adjacent_window_both w237SquareQ 0 w237SquareP 346 w237SquareQ w237SquareU 2 10
    w237SquarePrimeQ w237SquarePrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w237SquareComplete : intervalExcluded 2 w237SquareU :=
  intervalExcluded_join _ _ _ _ w236Complete w237SquareWindow (by decide +kernel)
theorem gap_at_least_three_w237Square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w237SquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w237SquareComplete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w237SquarePrimeQ
#print axioms w237SquareWindow
#print axioms gap_at_least_three_w237Square
end Erdos287
