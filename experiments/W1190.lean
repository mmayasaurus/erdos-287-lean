module
public import W1189
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1190P : Nat := 63292699
def w1190H : Nat := w1190P^445
def w1190N : Nat := 2*w1190H
def w1190Q : Nat := w1190N-1
def w1190U : Nat := 13590*(w1190Q/5000)
private theorem w1190BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1190BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1190BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1190BasePrime167441 : Nat.Prime 167441 := by norm_num
private theorem w1190BasePrime63292699 : Nat.Prime 63292699 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,1),(167441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1190BasePrime2 | exact w1190BasePrime3 | exact w1190BasePrime7 | exact w1190BasePrime167441
  · decide +kernel
theorem w1190PrimeP : w1190P.Prime := w1190BasePrime63292699
theorem w1190PrimeQ : w1190Q.Prime :=
  companion_pair_pocklington w1190P 445 w1190Q w1190N 3 11535 w1190PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1190Window : intervalExcluded (w1190Q+1) w1190U :=
  prime_power_adjacent_window_both w1190Q 0 w1190P 444 w1190Q w1190U 2 5
    w1190PrimeQ w1190PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1190Complete : intervalExcluded 2 w1190U :=
  intervalExcluded_join _ _ _ _ w1189Complete w1190Window (by decide +kernel)
theorem gap_at_least_three_w1190 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1190U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1190Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1190PrimeQ
#print axioms w1190Window
#print axioms gap_at_least_three_w1190
end Erdos287
