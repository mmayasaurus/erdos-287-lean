module
public import W1498
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1499P : Nat := 14203766573
def w1499H : Nat := w1499P^347
def w1499N : Nat := 6*w1499H
def w1499Q : Nat := w1499N-1
def w1499U : Nat := 13590*(w1499Q/5000)
private theorem w1499BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1499BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1499BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w1499BasePrime188609 : Nat.Prime 188609 := by norm_num
private theorem w1499BasePrime14203766573 : Nat.Prime 14203766573 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(67,1),(281,1),(188609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1499BasePrime2 | exact w1499BasePrime67 | exact w1499BasePrime281 | exact w1499BasePrime188609
  · decide +kernel
theorem w1499PrimeP : w1499P.Prime := w1499BasePrime14203766573
theorem w1499PrimeQ : w1499Q.Prime :=
  companion_pair_pocklington w1499P 347 w1499Q w1499N 4 11707 w1499PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1499Window : intervalExcluded (w1499Q+1) w1499U :=
  prime_power_adjacent_window_both w1499Q 0 w1499P 346 w1499Q w1499U 2 16
    w1499PrimeQ w1499PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1499Complete : intervalExcluded 2 w1499U :=
  intervalExcluded_join _ _ _ _ w1498Complete w1499Window (by decide +kernel)
theorem gap_at_least_three_w1499 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1499U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1499Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1499PrimeQ
#print axioms w1499Window
#print axioms gap_at_least_three_w1499
end Erdos287
