module
public import W1530
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1531P : Nat := 49894159493
def w1531H : Nat := w1531P^330
def w1531N : Nat := 2*w1531H
def w1531Q : Nat := w1531N-1
def w1531U : Nat := 13590*(w1531Q/5000)
private theorem w1531BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1531BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1531BasePrime857 : Nat.Prime 857 := by norm_num
private theorem w1531BasePrime136027 : Nat.Prime 136027 := by norm_num
private theorem w1531BasePrime49894159493 : Nat.Prime 49894159493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(107,1),(857,1),(136027,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1531BasePrime2 | exact w1531BasePrime107 | exact w1531BasePrime857 | exact w1531BasePrime136027
  · decide +kernel
theorem w1531PrimeP : w1531P.Prime := w1531BasePrime49894159493
theorem w1531PrimeQ : w1531Q.Prime :=
  companion_pair_pocklington w1531P 330 w1531Q w1531N 3 11730 w1531PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1531Window : intervalExcluded (w1531Q+1) w1531U :=
  prime_power_adjacent_window_both w1531Q 0 w1531P 329 w1531Q w1531U 2 5
    w1531PrimeQ w1531PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1531Complete : intervalExcluded 2 w1531U :=
  intervalExcluded_join _ _ _ _ w1530Complete w1531Window (by decide +kernel)
theorem gap_at_least_three_w1531 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1531U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1531Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1531PrimeQ
#print axioms w1531Window
#print axioms gap_at_least_three_w1531
end Erdos287
