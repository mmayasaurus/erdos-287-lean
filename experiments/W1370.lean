module
public import W1369
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1370P : Nat := 8884661713
def w1370H : Nat := w1370P^352
def w1370N : Nat := 8*w1370H
def w1370Q : Nat := w1370N-1
def w1370U : Nat := 13590*(w1370Q/5000)
private theorem w1370BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1370BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1370BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1370BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1370BasePrime19963 : Nat.Prime 19963 := by norm_num
private theorem w1370BasePrime1517189 : Nat.Prime 1517189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19,1),(19963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1370BasePrime2 | exact w1370BasePrime19 | exact w1370BasePrime19963
  · decide +kernel
private theorem w1370BasePrime3034379 : Nat.Prime 3034379 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1517189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1370BasePrime2 | exact w1370BasePrime1517189
  · decide +kernel
private theorem w1370BasePrime8884661713 : Nat.Prime 8884661713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(61,1),(3034379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1370BasePrime2 | exact w1370BasePrime3 | exact w1370BasePrime61 | exact w1370BasePrime3034379
  · decide +kernel
theorem w1370PrimeP : w1370P.Prime := w1370BasePrime8884661713
theorem w1370PrimeQ : w1370Q.Prime :=
  companion_pair_pocklington w1370P 352 w1370Q w1370N 3 11638 w1370PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1370Window : intervalExcluded (w1370Q+1) w1370U :=
  prime_power_adjacent_window_both w1370Q 0 w1370P 351 w1370Q w1370U 2 21
    w1370PrimeQ w1370PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1370Complete : intervalExcluded 2 w1370U :=
  intervalExcluded_join _ _ _ _ w1369Complete w1370Window (by decide +kernel)
theorem gap_at_least_three_w1370 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1370U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1370Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1370PrimeQ
#print axioms w1370Window
#print axioms gap_at_least_three_w1370
end Erdos287
