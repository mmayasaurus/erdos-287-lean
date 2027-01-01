module
public import W1706
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1707P : Nat := 5475670793
def w1707H : Nat := w1707P^366
def w1707N : Nat := 6*w1707H
def w1707Q : Nat := w1707N-1
def w1707U : Nat := 13590*(w1707Q/5000)
private theorem w1707BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1707BasePrime1153 : Nat.Prime 1153 := by norm_num
private theorem w1707BasePrime593633 : Nat.Prime 593633 := by norm_num
private theorem w1707BasePrime5475670793 : Nat.Prime 5475670793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1153,1),(593633,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1707BasePrime2 | exact w1707BasePrime1153 | exact w1707BasePrime593633
  · decide +kernel
theorem w1707PrimeP : w1707P.Prime := w1707BasePrime5475670793
theorem w1707PrimeQ : w1707Q.Prime :=
  companion_pair_pocklington w1707P 366 w1707Q w1707N 3 11844 w1707PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1707Window : intervalExcluded (w1707Q+1) w1707U :=
  prime_power_adjacent_window_both w1707Q 0 w1707P 365 w1707Q w1707U 2 16
    w1707PrimeQ w1707PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1707Complete : intervalExcluded 2 w1707U :=
  intervalExcluded_join _ _ _ _ w1706Complete w1707Window (by decide +kernel)
theorem gap_at_least_three_w1707 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1707U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1707Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1707PrimeQ
#print axioms w1707Window
#print axioms gap_at_least_three_w1707
end Erdos287
