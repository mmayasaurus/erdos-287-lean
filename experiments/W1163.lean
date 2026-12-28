module
public import W1162
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1163P : Nat := 4907687
def w1163H : Nat := w1163P^518
def w1163N : Nat := 6*w1163H
def w1163Q : Nat := w1163N-1
def w1163U : Nat := 13590*(w1163Q/5000)
private theorem w1163BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1163BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1163BasePrime350549 : Nat.Prime 350549 := by norm_num
private theorem w1163BasePrime4907687 : Nat.Prime 4907687 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(350549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1163BasePrime2 | exact w1163BasePrime7 | exact w1163BasePrime350549
  · decide +kernel
theorem w1163PrimeP : w1163P.Prime := w1163BasePrime4907687
theorem w1163PrimeQ : w1163Q.Prime :=
  companion_pair_pocklington w1163P 518 w1163Q w1163N 3 11517 w1163PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1163Window : intervalExcluded (w1163Q+1) w1163U :=
  prime_power_adjacent_window_both w1163Q 0 w1163P 517 w1163Q w1163U 2 16
    w1163PrimeQ w1163PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1163Complete : intervalExcluded 2 w1163U :=
  intervalExcluded_join _ _ _ _ w1162Complete w1163Window (by decide +kernel)
theorem gap_at_least_three_w1163 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1163U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1163Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1163PrimeQ
#print axioms w1163Window
#print axioms gap_at_least_three_w1163
end Erdos287
