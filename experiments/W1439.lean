module
public import W1438
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1439P : Nat := 93287377
def w1439H : Nat := w1439P^441
def w1439N : Nat := 6*w1439H
def w1439Q : Nat := w1439N-1
def w1439U : Nat := 13590*(w1439Q/5000)
private theorem w1439BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1439BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1439BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1439BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1439BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1439BasePrime93287377 : Nat.Prime 93287377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,4),(7,2),(13,1),(113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1439BasePrime2 | exact w1439BasePrime3 | exact w1439BasePrime7 | exact w1439BasePrime13 | exact w1439BasePrime113
  · decide +kernel
theorem w1439PrimeP : w1439P.Prime := w1439BasePrime93287377
theorem w1439PrimeQ : w1439Q.Prime :=
  companion_pair_pocklington w1439P 441 w1439Q w1439N 4 11680 w1439PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1439Window : intervalExcluded (w1439Q+1) w1439U :=
  prime_power_adjacent_window_both w1439Q 0 w1439P 440 w1439Q w1439U 2 16
    w1439PrimeQ w1439PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1439Complete : intervalExcluded 2 w1439U :=
  intervalExcluded_join _ _ _ _ w1438Complete w1439Window (by decide +kernel)
theorem gap_at_least_three_w1439 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1439U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1439Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1439PrimeQ
#print axioms w1439Window
#print axioms gap_at_least_three_w1439
end Erdos287
