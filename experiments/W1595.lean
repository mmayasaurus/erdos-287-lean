module
public import W1594
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1595P : Nat := 3739993
def w1595H : Nat := w1595P^539
def w1595N : Nat := 2*w1595H
def w1595Q : Nat := w1595N-1
def w1595U : Nat := 13590*(w1595Q/5000)
private theorem w1595BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1595BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1595BasePrime155833 : Nat.Prime 155833 := by norm_num
private theorem w1595BasePrime3739993 : Nat.Prime 3739993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,3),(3,1),(155833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1595BasePrime2 | exact w1595BasePrime3 | exact w1595BasePrime155833
  · decide +kernel
theorem w1595PrimeP : w1595P.Prime := w1595BasePrime3739993
theorem w1595PrimeQ : w1595Q.Prime :=
  companion_pair_pocklington w1595P 539 w1595Q w1595N 3 11771 w1595PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1595Window : intervalExcluded (w1595Q+1) w1595U :=
  prime_power_adjacent_window_both w1595Q 0 w1595P 538 w1595Q w1595U 2 5
    w1595PrimeQ w1595PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1595Complete : intervalExcluded 2 w1595U :=
  intervalExcluded_join _ _ _ _ w1594Complete w1595Window (by decide +kernel)
theorem gap_at_least_three_w1595 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1595U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1595Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1595PrimeQ
#print axioms w1595Window
#print axioms gap_at_least_three_w1595
end Erdos287
