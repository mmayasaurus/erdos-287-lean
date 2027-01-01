module
public import W1464
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1465P : Nat := 84402807487
def w1465H : Nat := w1465P^322
def w1465N : Nat := 2*w1465H
def w1465Q : Nat := w1465N-1
def w1465U : Nat := 13590*(w1465Q/5000)
private theorem w1465BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1465BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1465BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1465BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1465BasePrime59357 : Nat.Prime 59357 := by norm_num
private theorem w1465BasePrime38225909 : Nat.Prime 38225909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(23,1),(59357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1465BasePrime2 | exact w1465BasePrime7 | exact w1465BasePrime23 | exact w1465BasePrime59357
  · decide +kernel
private theorem w1465BasePrime305807273 : Nat.Prime 305807273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(38225909,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1465BasePrime2 | exact w1465BasePrime38225909
  · decide +kernel
private theorem w1465BasePrime611614547 : Nat.Prime 611614547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(305807273,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1465BasePrime2 | exact w1465BasePrime305807273
  · decide +kernel
private theorem w1465BasePrime84402807487 : Nat.Prime 84402807487 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(611614547,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1465BasePrime2 | exact w1465BasePrime3 | exact w1465BasePrime23 | exact w1465BasePrime611614547
  · decide +kernel
theorem w1465PrimeP : w1465P.Prime := w1465BasePrime84402807487
theorem w1465PrimeQ : w1465Q.Prime :=
  companion_pair_pocklington w1465P 322 w1465Q w1465N 3 11690 w1465PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1465Window : intervalExcluded (w1465Q+1) w1465U :=
  prime_power_adjacent_window_both w1465Q 0 w1465P 321 w1465Q w1465U 2 5
    w1465PrimeQ w1465PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1465Complete : intervalExcluded 2 w1465U :=
  intervalExcluded_join _ _ _ _ w1464Complete w1465Window (by decide +kernel)
theorem gap_at_least_three_w1465 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1465U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1465Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1465PrimeQ
#print axioms w1465Window
#print axioms gap_at_least_three_w1465
end Erdos287
