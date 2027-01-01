module
public import W1775
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1776P : Nat := 4120607
def w1776H : Nat := w1776P^541
def w1776N : Nat := 6*w1776H
def w1776Q : Nat := w1776N-1
def w1776U : Nat := 13590*(w1776Q/5000)
private theorem w1776BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1776BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1776BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1776BasePrime2213 : Nat.Prime 2213 := by norm_num
private theorem w1776BasePrime4120607 : Nat.Prime 4120607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,2),(19,1),(2213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1776BasePrime2 | exact w1776BasePrime7 | exact w1776BasePrime19 | exact w1776BasePrime2213
  · decide +kernel
theorem w1776PrimeP : w1776P.Prime := w1776BasePrime4120607
theorem w1776PrimeQ : w1776Q.Prime :=
  companion_pair_pocklington w1776P 541 w1776Q w1776N 4 11892 w1776PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1776Window : intervalExcluded (w1776Q+1) w1776U :=
  prime_power_adjacent_window_both w1776Q 0 w1776P 540 w1776Q w1776U 2 16
    w1776PrimeQ w1776PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1776Complete : intervalExcluded 2 w1776U :=
  intervalExcluded_join _ _ _ _ w1775Complete w1776Window (by decide +kernel)
theorem gap_at_least_three_w1776 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1776U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1776Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1776PrimeQ
#print axioms w1776Window
#print axioms gap_at_least_three_w1776
end Erdos287
