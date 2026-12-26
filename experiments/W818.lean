module
public import W817
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w818P : Nat := 2907529
def w818H : Nat := w818P^526
def w818N : Nat := 2*w818H
def w818Q : Nat := w818N-1
def w818U : Nat := 13590*(w818Q/5000)
private theorem w818BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w818BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w818BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w818BasePrime9319 : Nat.Prime 9319 := by norm_num
private theorem w818BasePrime2907529 : Nat.Prime 2907529 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,3),(3,1),(13,1),(9319,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w818BasePrime2 | exact w818BasePrime3 | exact w818BasePrime13 | exact w818BasePrime9319
  · decide +kernel
theorem w818PrimeP : w818P.Prime := w818BasePrime2907529
theorem w818PrimeQ : w818Q.Prime :=
  companion_pair_pocklington w818P 526 w818Q w818N 5 11296 w818PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w818Window : intervalExcluded (w818Q+1) w818U :=
  prime_power_adjacent_window_both w818Q 0 w818P 525 w818Q w818U 2 5
    w818PrimeQ w818PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w818Complete : intervalExcluded 2 w818U :=
  intervalExcluded_join _ _ _ _ w817Complete w818Window (by decide +kernel)
theorem gap_at_least_three_w818 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w818U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w818Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w818PrimeQ
#print axioms w818Window
#print axioms gap_at_least_three_w818
end Erdos287
