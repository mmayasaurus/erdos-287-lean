module
public import W335
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w336P : Nat := 4327727
def w336H : Nat := w336P^499
def w336N : Nat := 6*w336H
def w336Q : Nat := w336N-1
def w336U : Nat := 13590*(w336Q/5000)
private theorem w336BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w336BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w336BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w336BasePrime7237 : Nat.Prime 7237 := by norm_num
private theorem w336BasePrime4327727 : Nat.Prime 4327727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(23,1),(7237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w336BasePrime2 | exact w336BasePrime13 | exact w336BasePrime23 | exact w336BasePrime7237
  · decide +kernel
theorem w336PrimeP : w336P.Prime := w336BasePrime4327727
theorem w336PrimeQ : w336Q.Prime :=
  companion_pair_pocklington w336P 499 w336Q w336N 3 11005 w336PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w336Window : intervalExcluded (w336Q+1) w336U :=
  prime_power_adjacent_window_both w336Q 0 w336P 498 w336Q w336U 2 16
    w336PrimeQ w336PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w336Complete : intervalExcluded 2 w336U :=
  intervalExcluded_join _ _ _ _ w335Complete w336Window (by decide +kernel)
theorem gap_at_least_three_w336 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w336U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w336Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w336PrimeQ
#print axioms w336Window
#print axioms gap_at_least_three_w336
end Erdos287
