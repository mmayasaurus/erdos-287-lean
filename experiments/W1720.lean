module
public import W1719
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1720P : Nat := 237966247
def w1720H : Nat := w1720P^426
def w1720N : Nat := 2*w1720H
def w1720Q : Nat := w1720N-1
def w1720U : Nat := 13590*(w1720Q/5000)
private theorem w1720BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1720BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1720BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1720BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1720BasePrime4423 : Nat.Prime 4423 := by norm_num
private theorem w1720BasePrime237966247 : Nat.Prime 237966247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(7,2),(61,1),(4423,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1720BasePrime2 | exact w1720BasePrime3 | exact w1720BasePrime7 | exact w1720BasePrime61 | exact w1720BasePrime4423
  · decide +kernel
theorem w1720PrimeP : w1720P.Prime := w1720BasePrime237966247
theorem w1720PrimeQ : w1720Q.Prime :=
  companion_pair_pocklington w1720P 426 w1720Q w1720N 3 11856 w1720PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1720Window : intervalExcluded (w1720Q+1) w1720U :=
  prime_power_adjacent_window_both w1720Q 0 w1720P 425 w1720Q w1720U 2 5
    w1720PrimeQ w1720PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1720Complete : intervalExcluded 2 w1720U :=
  intervalExcluded_join _ _ _ _ w1719Complete w1720Window (by decide +kernel)
theorem gap_at_least_three_w1720 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1720U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1720Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1720PrimeQ
#print axioms w1720Window
#print axioms gap_at_least_three_w1720
end Erdos287
