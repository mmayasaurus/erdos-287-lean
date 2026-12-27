module
public import W1004
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1005P : Nat := 11109158369
def w1005H : Nat := w1005P^342
def w1005N : Nat := 2*w1005H
def w1005Q : Nat := w1005N-1
def w1005U : Nat := 13590*(w1005Q/5000)
private theorem w1005BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1005BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1005BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1005BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1005BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1005BasePrime2347 : Nat.Prime 2347 := by norm_num
private theorem w1005BasePrime11109158369 : Nat.Prime 11109158369 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(7,1),(11,1),(17,1),(113,1),(2347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1005BasePrime2 | exact w1005BasePrime7 | exact w1005BasePrime11 | exact w1005BasePrime17 | exact w1005BasePrime113 | exact w1005BasePrime2347
  · decide +kernel
theorem w1005PrimeP : w1005P.Prime := w1005BasePrime11109158369
theorem w1005PrimeQ : w1005Q.Prime :=
  companion_pair_pocklington w1005P 342 w1005Q w1005N 21 11415 w1005PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1005Window : intervalExcluded (w1005Q+1) w1005U :=
  prime_power_adjacent_window_both w1005Q 0 w1005P 341 w1005Q w1005U 2 5
    w1005PrimeQ w1005PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1005Complete : intervalExcluded 2 w1005U :=
  intervalExcluded_join _ _ _ _ w1004Complete w1005Window (by decide +kernel)
theorem gap_at_least_three_w1005 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1005U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1005Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1005PrimeQ
#print axioms w1005Window
#print axioms gap_at_least_three_w1005
end Erdos287
