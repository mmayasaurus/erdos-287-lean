module
public import W1093
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1094P : Nat := 24778697
def w1094H : Nat := w1094P^467
def w1094N : Nat := 4*w1094H
def w1094Q : Nat := w1094N-1
def w1094U : Nat := 13590*(w1094Q/5000)
private theorem w1094BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1094BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w1094BasePrime22283 : Nat.Prime 22283 := by norm_num
private theorem w1094BasePrime24778697 : Nat.Prime 24778697 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(139,1),(22283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1094BasePrime2 | exact w1094BasePrime139 | exact w1094BasePrime22283
  · decide +kernel
theorem w1094PrimeP : w1094P.Prime := w1094BasePrime24778697
theorem w1094PrimeQ : w1094Q.Prime :=
  companion_pair_pocklington w1094P 467 w1094Q w1094N 4 11474 w1094PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1094Window : intervalExcluded (w1094Q+1) w1094U :=
  prime_power_adjacent_window_both w1094Q 0 w1094P 466 w1094Q w1094U 2 10
    w1094PrimeQ w1094PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1094Complete : intervalExcluded 2 w1094U :=
  intervalExcluded_join _ _ _ _ w1093Complete w1094Window (by decide +kernel)
theorem gap_at_least_three_w1094 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1094U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1094Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1094PrimeQ
#print axioms w1094Window
#print axioms gap_at_least_three_w1094
end Erdos287
