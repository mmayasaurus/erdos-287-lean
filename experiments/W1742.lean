module
public import W1741
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1742P : Nat := 3898639
def w1742H : Nat := w1742P^542
def w1742N : Nat := 2*w1742H
def w1742Q : Nat := w1742N-1
def w1742U : Nat := 13590*(w1742Q/5000)
private theorem w1742BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1742BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1742BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1742BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1742BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1742BasePrime3898639 : Nat.Prime 3898639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,3),(23,1),(43,1),(73,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1742BasePrime2 | exact w1742BasePrime3 | exact w1742BasePrime23 | exact w1742BasePrime43 | exact w1742BasePrime73
  · decide +kernel
theorem w1742PrimeP : w1742P.Prime := w1742BasePrime3898639
theorem w1742PrimeQ : w1742Q.Prime :=
  companion_pair_pocklington w1742P 542 w1742Q w1742N 5 11869 w1742PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1742Window : intervalExcluded (w1742Q+1) w1742U :=
  prime_power_adjacent_window_both w1742Q 0 w1742P 541 w1742Q w1742U 2 5
    w1742PrimeQ w1742PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1742Complete : intervalExcluded 2 w1742U :=
  intervalExcluded_join _ _ _ _ w1741Complete w1742Window (by decide +kernel)
theorem gap_at_least_three_w1742 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1742U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1742Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1742PrimeQ
#print axioms w1742Window
#print axioms gap_at_least_three_w1742
end Erdos287
