module
public import W1759
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1760P : Nat := 15568879
def w1760H : Nat := w1760P^497
def w1760N : Nat := 6*w1760H
def w1760Q : Nat := w1760N-1
def w1760U : Nat := 13590*(w1760Q/5000)
private theorem w1760BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1760BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1760BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1760BasePrime199601 : Nat.Prime 199601 := by norm_num
private theorem w1760BasePrime15568879 : Nat.Prime 15568879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(199601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1760BasePrime2 | exact w1760BasePrime3 | exact w1760BasePrime13 | exact w1760BasePrime199601
  · decide +kernel
theorem w1760PrimeP : w1760P.Prime := w1760BasePrime15568879
theorem w1760PrimeQ : w1760Q.Prime :=
  companion_pair_pocklington w1760P 497 w1760Q w1760N 3 11878 w1760PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1760Window : intervalExcluded (w1760Q+1) w1760U :=
  prime_power_adjacent_window_both w1760Q 0 w1760P 496 w1760Q w1760U 2 16
    w1760PrimeQ w1760PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1760Complete : intervalExcluded 2 w1760U :=
  intervalExcluded_join _ _ _ _ w1759Complete w1760Window (by decide +kernel)
theorem gap_at_least_three_w1760 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1760U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1760Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1760PrimeQ
#print axioms w1760Window
#print axioms gap_at_least_three_w1760
end Erdos287
