module
public import W1499
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1500P : Nat := 14231513629
def w1500H : Nat := w1500P^347
def w1500N : Nat := 6*w1500H
def w1500Q : Nat := w1500N-1
def w1500U : Nat := 13590*(w1500Q/5000)
private theorem w1500BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1500BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1500BasePrime4723 : Nat.Prime 4723 := by norm_num
private theorem w1500BasePrime83701 : Nat.Prime 83701 := by norm_num
private theorem w1500BasePrime14231513629 : Nat.Prime 14231513629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(4723,1),(83701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1500BasePrime2 | exact w1500BasePrime3 | exact w1500BasePrime4723 | exact w1500BasePrime83701
  · decide +kernel
theorem w1500PrimeP : w1500P.Prime := w1500BasePrime14231513629
theorem w1500PrimeQ : w1500Q.Prime :=
  companion_pair_pocklington w1500P 347 w1500Q w1500N 3 11708 w1500PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1500Window : intervalExcluded (w1500Q+1) w1500U :=
  prime_power_adjacent_window_both w1500Q 0 w1500P 346 w1500Q w1500U 2 16
    w1500PrimeQ w1500PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1500Complete : intervalExcluded 2 w1500U :=
  intervalExcluded_join _ _ _ _ w1499Complete w1500Window (by decide +kernel)
theorem gap_at_least_three_w1500 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1500U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1500Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1500PrimeQ
#print axioms w1500Window
#print axioms gap_at_least_three_w1500
end Erdos287
