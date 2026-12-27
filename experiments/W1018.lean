module
public import W1017
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1018P : Nat := 2394503
def w1018H : Nat := w1018P^539
def w1018N : Nat := 4*w1018H
def w1018Q : Nat := w1018N-1
def w1018U : Nat := 13590*(w1018Q/5000)
private theorem w1018BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1018BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1018BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1018BasePrime3511 : Nat.Prime 3511 := by norm_num
private theorem w1018BasePrime2394503 : Nat.Prime 2394503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(31,1),(3511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1018BasePrime2 | exact w1018BasePrime11 | exact w1018BasePrime31 | exact w1018BasePrime3511
  · decide +kernel
theorem w1018PrimeP : w1018P.Prime := w1018BasePrime2394503
theorem w1018PrimeQ : w1018Q.Prime :=
  companion_pair_pocklington w1018P 539 w1018Q w1018N 3 11426 w1018PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1018Window : intervalExcluded (w1018Q+1) w1018U :=
  prime_power_adjacent_window_both w1018Q 0 w1018P 538 w1018Q w1018U 2 10
    w1018PrimeQ w1018PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1018Complete : intervalExcluded 2 w1018U :=
  intervalExcluded_join _ _ _ _ w1017Complete w1018Window (by decide +kernel)
theorem gap_at_least_three_w1018 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1018U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1018Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1018PrimeQ
#print axioms w1018Window
#print axioms gap_at_least_three_w1018
end Erdos287
