module
public import W1547
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1548P : Nat := 46247869
def w1548H : Nat := w1548P^461
def w1548N : Nat := 6*w1548H
def w1548Q : Nat := w1548N-1
def w1548U : Nat := 13590*(w1548Q/5000)
private theorem w1548BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1548BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1548BasePrime428221 : Nat.Prime 428221 := by norm_num
private theorem w1548BasePrime46247869 : Nat.Prime 46247869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,3),(428221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1548BasePrime2 | exact w1548BasePrime3 | exact w1548BasePrime428221
  · decide +kernel
theorem w1548PrimeP : w1548P.Prime := w1548BasePrime46247869
theorem w1548PrimeQ : w1548Q.Prime :=
  companion_pair_pocklington w1548P 461 w1548Q w1548N 3 11742 w1548PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1548Window : intervalExcluded (w1548Q+1) w1548U :=
  prime_power_adjacent_window_both w1548Q 0 w1548P 460 w1548Q w1548U 2 16
    w1548PrimeQ w1548PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1548Complete : intervalExcluded 2 w1548U :=
  intervalExcluded_join _ _ _ _ w1547Complete w1548Window (by decide +kernel)
theorem gap_at_least_three_w1548 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1548U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1548Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1548PrimeQ
#print axioms w1548Window
#print axioms gap_at_least_three_w1548
end Erdos287
