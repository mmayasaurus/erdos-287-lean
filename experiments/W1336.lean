module
public import W1335
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1336P : Nat := 88142111
def w1336H : Nat := w1336P^440
def w1336N : Nat := 2*w1336H
def w1336Q : Nat := w1336N-1
def w1336U : Nat := 13590*(w1336Q/5000)
private theorem w1336BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1336BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1336BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1336BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1336BasePrime4357 : Nat.Prime 4357 := by norm_num
private theorem w1336BasePrime88142111 : Nat.Prime 88142111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(7,1),(17,2),(4357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1336BasePrime2 | exact w1336BasePrime5 | exact w1336BasePrime7 | exact w1336BasePrime17 | exact w1336BasePrime4357
  · decide +kernel
theorem w1336PrimeP : w1336P.Prime := w1336BasePrime88142111
theorem w1336PrimeQ : w1336Q.Prime :=
  companion_pair_pocklington w1336P 440 w1336Q w1336N 17 11616 w1336PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1336Window : intervalExcluded (w1336Q+1) w1336U :=
  prime_power_adjacent_window_both w1336Q 0 w1336P 439 w1336Q w1336U 2 5
    w1336PrimeQ w1336PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1336Complete : intervalExcluded 2 w1336U :=
  intervalExcluded_join _ _ _ _ w1335Complete w1336Window (by decide +kernel)
theorem gap_at_least_three_w1336 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1336U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1336Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1336PrimeQ
#print axioms w1336Window
#print axioms gap_at_least_three_w1336
end Erdos287
