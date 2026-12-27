module
public import W917
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w918P : Nat := 3439207
def w918H : Nat := w918P^523
def w918N : Nat := 6*w918H
def w918Q : Nat := w918N-1
def w918U : Nat := 13590*(w918Q/5000)
private theorem w918BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w918BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w918BasePrime63689 : Nat.Prime 63689 := by norm_num
private theorem w918BasePrime3439207 : Nat.Prime 3439207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(63689,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w918BasePrime2 | exact w918BasePrime3 | exact w918BasePrime63689
  · decide +kernel
theorem w918PrimeP : w918P.Prime := w918BasePrime3439207
theorem w918PrimeQ : w918Q.Prime :=
  companion_pair_pocklington w918P 523 w918Q w918N 3 11360 w918PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w918Window : intervalExcluded (w918Q+1) w918U :=
  prime_power_adjacent_window_both w918Q 0 w918P 522 w918Q w918U 2 16
    w918PrimeQ w918PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w918Complete : intervalExcluded 2 w918U :=
  intervalExcluded_join _ _ _ _ w917Complete w918Window (by decide +kernel)
theorem gap_at_least_three_w918 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w918U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w918Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w918PrimeQ
#print axioms w918Window
#print axioms gap_at_least_three_w918
end Erdos287
