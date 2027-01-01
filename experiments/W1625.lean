module
public import W1624
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1625P : Nat := 1725432774763
def w1625H : Nat := w1625P^290
def w1625N : Nat := 8*w1625H
def w1625Q : Nat := w1625N-1
def w1625U : Nat := 13590*(w1625Q/5000)
private theorem w1625BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1625BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1625BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1625BasePrime40867 : Nat.Prime 40867 := by norm_num
private theorem w1625BasePrime305947 : Nat.Prime 305947 := by norm_num
private theorem w1625BasePrime1725432774763 : Nat.Prime 1725432774763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(3,1),(23,1),(40867,1),(305947,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1625BasePrime2 | exact w1625BasePrime3 | exact w1625BasePrime23 | exact w1625BasePrime40867 | exact w1625BasePrime305947
  · decide +kernel
theorem w1625PrimeP : w1625P.Prime := w1625BasePrime1725432774763
theorem w1625PrimeQ : w1625Q.Prime :=
  companion_pair_pocklington w1625P 290 w1625Q w1625N 4 11793 w1625PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1625Window : intervalExcluded (w1625Q+1) w1625U :=
  prime_power_adjacent_window_both w1625Q 0 w1625P 289 w1625Q w1625U 2 21
    w1625PrimeQ w1625PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1625Complete : intervalExcluded 2 w1625U :=
  intervalExcluded_join _ _ _ _ w1624Complete w1625Window (by decide +kernel)
theorem gap_at_least_three_w1625 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1625U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1625Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1625PrimeQ
#print axioms w1625Window
#print axioms gap_at_least_three_w1625
end Erdos287
