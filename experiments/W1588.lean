module
public import W1587
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1588P : Nat := 22690240609
def w1588H : Nat := w1588P^342
def w1588N : Nat := 2*w1588H
def w1588Q : Nat := w1588N-1
def w1588U : Nat := 13590*(w1588Q/5000)
private theorem w1588BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1588BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1588BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1588BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1588BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1588BasePrime35099 : Nat.Prime 35099 := by norm_num
private theorem w1588BasePrime33765239 : Nat.Prime 33765239 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(13,1),(37,1),(35099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1588BasePrime2 | exact w1588BasePrime13 | exact w1588BasePrime37 | exact w1588BasePrime35099
  · decide +kernel
private theorem w1588BasePrime22690240609 : Nat.Prime 22690240609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,5),(3,1),(7,1),(33765239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1588BasePrime2 | exact w1588BasePrime3 | exact w1588BasePrime7 | exact w1588BasePrime33765239
  · decide +kernel
theorem w1588PrimeP : w1588P.Prime := w1588BasePrime22690240609
theorem w1588PrimeQ : w1588Q.Prime :=
  companion_pair_pocklington w1588P 342 w1588Q w1588N 9 11768 w1588PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1588Window : intervalExcluded (w1588Q+1) w1588U :=
  prime_power_adjacent_window_both w1588Q 0 w1588P 341 w1588Q w1588U 2 5
    w1588PrimeQ w1588PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1588Complete : intervalExcluded 2 w1588U :=
  intervalExcluded_join _ _ _ _ w1587Complete w1588Window (by decide +kernel)
theorem gap_at_least_three_w1588 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1588U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1588Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1588PrimeQ
#print axioms w1588Window
#print axioms gap_at_least_three_w1588
end Erdos287
