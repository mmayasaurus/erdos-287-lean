module
public import W1589
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1590P : Nat := 74380793
def w1590H : Nat := w1590P^450
def w1590N : Nat := 2*w1590H
def w1590Q : Nat := w1590N-1
def w1590U : Nat := 13590*(w1590Q/5000)
private theorem w1590BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1590BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1590BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1590BasePrime30187 : Nat.Prime 30187 := by norm_num
private theorem w1590BasePrime4648799 : Nat.Prime 4648799 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(11,1),(30187,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1590BasePrime2 | exact w1590BasePrime7 | exact w1590BasePrime11 | exact w1590BasePrime30187
  · decide +kernel
private theorem w1590BasePrime9297599 : Nat.Prime 9297599 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(4648799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1590BasePrime2 | exact w1590BasePrime4648799
  · decide +kernel
private theorem w1590BasePrime74380793 : Nat.Prime 74380793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(9297599,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1590BasePrime2 | exact w1590BasePrime9297599
  · decide +kernel
theorem w1590PrimeP : w1590P.Prime := w1590BasePrime74380793
theorem w1590PrimeQ : w1590Q.Prime :=
  companion_pair_pocklington w1590P 450 w1590Q w1590N 3 11769 w1590PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1590Window : intervalExcluded (w1590Q+1) w1590U :=
  prime_power_adjacent_window_both w1590Q 0 w1590P 449 w1590Q w1590U 2 5
    w1590PrimeQ w1590PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1590Complete : intervalExcluded 2 w1590U :=
  intervalExcluded_join _ _ _ _ w1589Complete w1590Window (by decide +kernel)
theorem gap_at_least_three_w1590 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1590U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1590Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1590PrimeQ
#print axioms w1590Window
#print axioms gap_at_least_three_w1590
end Erdos287
