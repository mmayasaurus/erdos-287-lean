module
public import W1040
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1041P : Nat := 1797904973
def w1041H : Nat := w1041P^372
def w1041N : Nat := 2*w1041H
def w1041Q : Nat := w1041N-1
def w1041U : Nat := 13590*(w1041Q/5000)
private theorem w1041BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1041BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1041BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1041BasePrime433439 : Nat.Prime 433439 := by norm_num
private theorem w1041BasePrime1797904973 : Nat.Prime 1797904973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(61,1),(433439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1041BasePrime2 | exact w1041BasePrime17 | exact w1041BasePrime61 | exact w1041BasePrime433439
  · decide +kernel
theorem w1041PrimeP : w1041P.Prime := w1041BasePrime1797904973
theorem w1041PrimeQ : w1041Q.Prime :=
  companion_pair_pocklington w1041P 372 w1041Q w1041N 17 11439 w1041PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1041Window : intervalExcluded (w1041Q+1) w1041U :=
  prime_power_adjacent_window_both w1041Q 0 w1041P 371 w1041Q w1041U 2 5
    w1041PrimeQ w1041PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1041Complete : intervalExcluded 2 w1041U :=
  intervalExcluded_join _ _ _ _ w1040Complete w1041Window (by decide +kernel)
theorem gap_at_least_three_w1041 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1041U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1041Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1041PrimeQ
#print axioms w1041Window
#print axioms gap_at_least_three_w1041
end Erdos287
