module
public import W1104
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1105P : Nat := 3031157
def w1105H : Nat := w1105P^533
def w1105N : Nat := 4*w1105H
def w1105Q : Nat := w1105N-1
def w1105U : Nat := 13590*(w1105Q/5000)
private theorem w1105BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1105BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1105BasePrime17623 : Nat.Prime 17623 := by norm_num
private theorem w1105BasePrime3031157 : Nat.Prime 3031157 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(43,1),(17623,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1105BasePrime2 | exact w1105BasePrime43 | exact w1105BasePrime17623
  · decide +kernel
theorem w1105PrimeP : w1105P.Prime := w1105BasePrime3031157
theorem w1105PrimeQ : w1105Q.Prime :=
  companion_pair_pocklington w1105P 533 w1105Q w1105N 3 11480 w1105PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1105Window : intervalExcluded (w1105Q+1) w1105U :=
  prime_power_adjacent_window_both w1105Q 0 w1105P 532 w1105Q w1105U 2 10
    w1105PrimeQ w1105PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1105Complete : intervalExcluded 2 w1105U :=
  intervalExcluded_join _ _ _ _ w1104Complete w1105Window (by decide +kernel)
theorem gap_at_least_three_w1105 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1105U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1105Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1105PrimeQ
#print axioms w1105Window
#print axioms gap_at_least_three_w1105
end Erdos287
