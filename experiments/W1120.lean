module
public import W1119
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1120P : Nat := 9643553
def w1120H : Nat := w1120P^495
def w1120N : Nat := 4*w1120H
def w1120Q : Nat := w1120N-1
def w1120U : Nat := 13590*(w1120Q/5000)
private theorem w1120BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1120BasePrime301361 : Nat.Prime 301361 := by norm_num
private theorem w1120BasePrime9643553 : Nat.Prime 9643553 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(301361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1120BasePrime2 | exact w1120BasePrime301361
  · decide +kernel
theorem w1120PrimeP : w1120P.Prime := w1120BasePrime9643553
theorem w1120PrimeQ : w1120Q.Prime :=
  companion_pair_pocklington w1120P 495 w1120Q w1120N 3 11488 w1120PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1120Window : intervalExcluded (w1120Q+1) w1120U :=
  prime_power_adjacent_window_both w1120Q 0 w1120P 494 w1120Q w1120U 2 10
    w1120PrimeQ w1120PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1120Complete : intervalExcluded 2 w1120U :=
  intervalExcluded_join _ _ _ _ w1119Complete w1120Window (by decide +kernel)
theorem gap_at_least_three_w1120 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1120U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1120Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1120PrimeQ
#print axioms w1120Window
#print axioms gap_at_least_three_w1120
end Erdos287
