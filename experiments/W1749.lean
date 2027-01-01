module
public import W1748
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1749P : Nat := 195061428223483
def w1749H : Nat := w1749P^250
def w1749N : Nat := 8*w1749H
def w1749Q : Nat := w1749N-1
def w1749U : Nat := 13590*(w1749Q/5000)
private theorem w1749BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1749BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1749BasePrime8243 : Nat.Prime 8243 := by norm_num
private theorem w1749BasePrime39839 : Nat.Prime 39839 := by norm_num
private theorem w1749BasePrime49499 : Nat.Prime 49499 := by norm_num
private theorem w1749BasePrime32510238037247 : Nat.Prime 32510238037247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(8243,1),(39839,1),(49499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1749BasePrime2 | exact w1749BasePrime8243 | exact w1749BasePrime39839 | exact w1749BasePrime49499
  · decide +kernel
private theorem w1749BasePrime195061428223483 : Nat.Prime 195061428223483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(32510238037247,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1749BasePrime2 | exact w1749BasePrime3 | exact w1749BasePrime32510238037247
  · decide +kernel
theorem w1749PrimeP : w1749P.Prime := w1749BasePrime195061428223483
theorem w1749PrimeQ : w1749Q.Prime :=
  companion_pair_pocklington w1749P 250 w1749Q w1749N 4 11872 w1749PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1749Window : intervalExcluded (w1749Q+1) w1749U :=
  prime_power_adjacent_window_both w1749Q 0 w1749P 249 w1749Q w1749U 2 21
    w1749PrimeQ w1749PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1749Complete : intervalExcluded 2 w1749U :=
  intervalExcluded_join _ _ _ _ w1748Complete w1749Window (by decide +kernel)
theorem gap_at_least_three_w1749 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1749U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1749Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1749PrimeQ
#print axioms w1749Window
#print axioms gap_at_least_three_w1749
end Erdos287
