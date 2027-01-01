module
public import W1650
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1651P : Nat := 18499769
def w1651H : Nat := w1651P^489
def w1651N : Nat := 6*w1651H
def w1651Q : Nat := w1651N-1
def w1651U : Nat := 13590*(w1651Q/5000)
private theorem w1651BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1651BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1651BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1651BasePrime17387 : Nat.Prime 17387 := by norm_num
private theorem w1651BasePrime18499769 : Nat.Prime 18499769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(7,1),(19,1),(17387,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1651BasePrime2 | exact w1651BasePrime7 | exact w1651BasePrime19 | exact w1651BasePrime17387
  · decide +kernel
theorem w1651PrimeP : w1651P.Prime := w1651BasePrime18499769
theorem w1651PrimeQ : w1651Q.Prime :=
  companion_pair_pocklington w1651P 489 w1651Q w1651N 3 11809 w1651PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1651Window : intervalExcluded (w1651Q+1) w1651U :=
  prime_power_adjacent_window_both w1651Q 0 w1651P 488 w1651Q w1651U 2 16
    w1651PrimeQ w1651PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1651Complete : intervalExcluded 2 w1651U :=
  intervalExcluded_join _ _ _ _ w1650Complete w1651Window (by decide +kernel)
theorem gap_at_least_three_w1651 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1651U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1651Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1651PrimeQ
#print axioms w1651Window
#print axioms gap_at_least_three_w1651
end Erdos287
