module
public import W1406
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1407P : Nat := 56291611
def w1407H : Nat := w1407P^453
def w1407N : Nat := 2*w1407H
def w1407Q : Nat := w1407N-1
def w1407U : Nat := 13590*(w1407Q/5000)
private theorem w1407BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1407BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1407BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1407BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1407BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1407BasePrime727 : Nat.Prime 727 := by norm_num
private theorem w1407BasePrime56291611 : Nat.Prime 56291611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(29,1),(89,1),(727,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1407BasePrime2 | exact w1407BasePrime3 | exact w1407BasePrime5 | exact w1407BasePrime29 | exact w1407BasePrime89 | exact w1407BasePrime727
  · decide +kernel
theorem w1407PrimeP : w1407P.Prime := w1407BasePrime56291611
theorem w1407PrimeQ : w1407Q.Prime :=
  companion_pair_pocklington w1407P 453 w1407Q w1407N 6 11666 w1407PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1407Window : intervalExcluded (w1407Q+1) w1407U :=
  prime_power_adjacent_window_both w1407Q 0 w1407P 452 w1407Q w1407U 2 5
    w1407PrimeQ w1407PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1407Complete : intervalExcluded 2 w1407U :=
  intervalExcluded_join _ _ _ _ w1406Complete w1407Window (by decide +kernel)
theorem gap_at_least_three_w1407 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1407U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1407Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1407PrimeQ
#print axioms w1407Window
#print axioms gap_at_least_three_w1407
end Erdos287
