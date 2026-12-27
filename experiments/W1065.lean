module
public import W1064
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1065P : Nat := 4000853
def w1065H : Nat := w1065P^522
def w1065N : Nat := 6*w1065H
def w1065Q : Nat := w1065N-1
def w1065U : Nat := 13590*(w1065Q/5000)
private theorem w1065BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1065BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1065BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1065BasePrime4903 : Nat.Prime 4903 := by norm_num
private theorem w1065BasePrime1000213 : Nat.Prime 1000213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(17,1),(4903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1065BasePrime2 | exact w1065BasePrime3 | exact w1065BasePrime17 | exact w1065BasePrime4903
  · decide +kernel
private theorem w1065BasePrime4000853 : Nat.Prime 4000853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1000213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1065BasePrime2 | exact w1065BasePrime1000213
  · decide +kernel
theorem w1065PrimeP : w1065P.Prime := w1065BasePrime4000853
theorem w1065PrimeQ : w1065Q.Prime :=
  companion_pair_pocklington w1065P 522 w1065Q w1065N 3 11453 w1065PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1065Window : intervalExcluded (w1065Q+1) w1065U :=
  prime_power_adjacent_window_both w1065Q 0 w1065P 521 w1065Q w1065U 2 16
    w1065PrimeQ w1065PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1065Complete : intervalExcluded 2 w1065U :=
  intervalExcluded_join _ _ _ _ w1064Complete w1065Window (by decide +kernel)
theorem gap_at_least_three_w1065 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1065U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1065Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1065PrimeQ
#print axioms w1065Window
#print axioms gap_at_least_three_w1065
end Erdos287
