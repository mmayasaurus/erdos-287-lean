module
public import W432
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w433P : Nat := 676399613
def w433H : Nat := w433P^377
def w433N : Nat := 6*w433H
def w433Q : Nat := w433N-1
def w433U : Nat := 13590*(w433Q/5000)
private theorem w433BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w433BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w433BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w433BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w433BasePrime821 : Nat.Prime 821 := by norm_num
private theorem w433BasePrime1006547 : Nat.Prime 1006547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(613,1),(821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w433BasePrime2 | exact w433BasePrime613 | exact w433BasePrime821
  · decide +kernel
private theorem w433BasePrime24157129 : Nat.Prime 24157129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(1006547,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w433BasePrime2 | exact w433BasePrime3 | exact w433BasePrime1006547
  · decide +kernel
private theorem w433BasePrime676399613 : Nat.Prime 676399613 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(24157129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w433BasePrime2 | exact w433BasePrime7 | exact w433BasePrime24157129
  · decide +kernel
theorem w433PrimeP : w433P.Prime := w433BasePrime676399613
theorem w433PrimeQ : w433Q.Prime :=
  companion_pair_pocklington w433P 377 w433Q w433N 3 11063 w433PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w433Window : intervalExcluded (w433Q+1) w433U :=
  prime_power_adjacent_window_both w433Q 0 w433P 376 w433Q w433U 2 16
    w433PrimeQ w433PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w433Complete : intervalExcluded 2 w433U :=
  intervalExcluded_join _ _ _ _ w432Complete w433Window (by decide +kernel)
theorem gap_at_least_three_w433 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w433U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w433Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w433PrimeQ
#print axioms w433Window
#print axioms gap_at_least_three_w433
end Erdos287
