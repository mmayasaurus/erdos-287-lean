module
public import W1610
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1611P : Nat := 10390567003
def w1611H : Nat := w1611P^354
def w1611N : Nat := 6*w1611H
def w1611Q : Nat := w1611N-1
def w1611U : Nat := 13590*(w1611Q/5000)
private theorem w1611BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1611BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1611BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1611BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1611BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w1611BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w1611BasePrime10390567003 : Nat.Prime 10390567003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(53,1),(151,1),(353,1),(613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1611BasePrime2 | exact w1611BasePrime3 | exact w1611BasePrime53 | exact w1611BasePrime151 | exact w1611BasePrime353 | exact w1611BasePrime613
  · decide +kernel
theorem w1611PrimeP : w1611P.Prime := w1611BasePrime10390567003
theorem w1611PrimeQ : w1611Q.Prime :=
  companion_pair_pocklington w1611P 354 w1611Q w1611N 3 11783 w1611PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1611Window : intervalExcluded (w1611Q+1) w1611U :=
  prime_power_adjacent_window_both w1611Q 0 w1611P 353 w1611Q w1611U 2 16
    w1611PrimeQ w1611PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1611Complete : intervalExcluded 2 w1611U :=
  intervalExcluded_join _ _ _ _ w1610Complete w1611Window (by decide +kernel)
theorem gap_at_least_three_w1611 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1611U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1611Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1611PrimeQ
#print axioms w1611Window
#print axioms gap_at_least_three_w1611
end Erdos287
