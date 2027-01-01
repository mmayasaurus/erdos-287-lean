module
public import W1737
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1738P : Nat := 60311113
def w1738H : Nat := w1738P^459
def w1738N : Nat := 6*w1738H
def w1738Q : Nat := w1738N-1
def w1738U : Nat := 13590*(w1738Q/5000)
private theorem w1738BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1738BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1738BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1738BasePrime58441 : Nat.Prime 58441 := by norm_num
private theorem w1738BasePrime60311113 : Nat.Prime 60311113 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(43,1),(58441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1738BasePrime2 | exact w1738BasePrime3 | exact w1738BasePrime43 | exact w1738BasePrime58441
  · decide +kernel
theorem w1738PrimeP : w1738P.Prime := w1738BasePrime60311113
theorem w1738PrimeQ : w1738Q.Prime :=
  companion_pair_pocklington w1738P 459 w1738Q w1738N 4 11867 w1738PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1738Window : intervalExcluded (w1738Q+1) w1738U :=
  prime_power_adjacent_window_both w1738Q 0 w1738P 458 w1738Q w1738U 2 16
    w1738PrimeQ w1738PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1738Complete : intervalExcluded 2 w1738U :=
  intervalExcluded_join _ _ _ _ w1737Complete w1738Window (by decide +kernel)
theorem gap_at_least_three_w1738 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1738U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1738Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1738PrimeQ
#print axioms w1738Window
#print axioms gap_at_least_three_w1738
end Erdos287
