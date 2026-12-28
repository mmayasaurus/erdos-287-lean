module
public import W1114
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1115P : Nat := 2334771217
def w1115H : Nat := w1115P^369
def w1115N : Nat := 2*w1115H
def w1115Q : Nat := w1115N-1
def w1115U : Nat := 13590*(w1115Q/5000)
private theorem w1115BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1115BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1115BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1115BasePrime967 : Nat.Prime 967 := by norm_num
private theorem w1115BasePrime2334771217 : Nat.Prime 2334771217 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,8),(23,1),(967,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1115BasePrime2 | exact w1115BasePrime3 | exact w1115BasePrime23 | exact w1115BasePrime967
  · decide +kernel
theorem w1115PrimeP : w1115P.Prime := w1115BasePrime2334771217
theorem w1115PrimeQ : w1115Q.Prime :=
  companion_pair_pocklington w1115P 369 w1115Q w1115N 3 11486 w1115PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1115Window : intervalExcluded (w1115Q+1) w1115U :=
  prime_power_adjacent_window_both w1115Q 0 w1115P 368 w1115Q w1115U 2 5
    w1115PrimeQ w1115PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1115Complete : intervalExcluded 2 w1115U :=
  intervalExcluded_join _ _ _ _ w1114Complete w1115Window (by decide +kernel)
theorem gap_at_least_three_w1115 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1115U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1115Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1115PrimeQ
#print axioms w1115Window
#print axioms gap_at_least_three_w1115
end Erdos287
