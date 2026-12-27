module
public import W865
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w866P : Nat := 123979523
def w866H : Nat := w866P^421
def w866N : Nat := 6*w866H
def w866Q : Nat := w866N-1
def w866U : Nat := 13590*(w866Q/5000)
private theorem w866BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w866BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w866BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w866BasePrime141853 : Nat.Prime 141853 := by norm_num
private theorem w866BasePrime123979523 : Nat.Prime 123979523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(19,1),(23,1),(141853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w866BasePrime2 | exact w866BasePrime19 | exact w866BasePrime23 | exact w866BasePrime141853
  · decide +kernel
theorem w866PrimeP : w866P.Prime := w866BasePrime123979523
theorem w866PrimeQ : w866Q.Prime :=
  companion_pair_pocklington w866P 421 w866Q w866N 3 11323 w866PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w866Window : intervalExcluded (w866Q+1) w866U :=
  prime_power_adjacent_window_both w866Q 0 w866P 420 w866Q w866U 2 16
    w866PrimeQ w866PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w866Complete : intervalExcluded 2 w866U :=
  intervalExcluded_join _ _ _ _ w865Complete w866Window (by decide +kernel)
theorem gap_at_least_three_w866 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w866U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w866Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w866PrimeQ
#print axioms w866Window
#print axioms gap_at_least_three_w866
end Erdos287
