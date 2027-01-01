module
public import W1553
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1554P : Nat := 2516372413
def w1554H : Nat := w1554P^376
def w1554N : Nat := 8*w1554H
def w1554Q : Nat := w1554N-1
def w1554U : Nat := 13590*(w1554Q/5000)
private theorem w1554BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1554BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1554BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1554BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1554BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1554BasePrime421 : Nat.Prime 421 := by norm_num
private theorem w1554BasePrime1651163 : Nat.Prime 1651163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(53,1),(421,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1554BasePrime2 | exact w1554BasePrime37 | exact w1554BasePrime53 | exact w1554BasePrime421
  · decide +kernel
private theorem w1554BasePrime2516372413 : Nat.Prime 2516372413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(127,1),(1651163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1554BasePrime2 | exact w1554BasePrime3 | exact w1554BasePrime127 | exact w1554BasePrime1651163
  · decide +kernel
theorem w1554PrimeP : w1554P.Prime := w1554BasePrime2516372413
theorem w1554PrimeQ : w1554Q.Prime :=
  companion_pair_pocklington w1554P 376 w1554Q w1554N 3 11746 w1554PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1554Window : intervalExcluded (w1554Q+1) w1554U :=
  prime_power_adjacent_window_both w1554Q 0 w1554P 375 w1554Q w1554U 2 21
    w1554PrimeQ w1554PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1554Complete : intervalExcluded 2 w1554U :=
  intervalExcluded_join _ _ _ _ w1553Complete w1554Window (by decide +kernel)
theorem gap_at_least_three_w1554 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1554U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1554Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1554PrimeQ
#print axioms w1554Window
#print axioms gap_at_least_three_w1554
end Erdos287
