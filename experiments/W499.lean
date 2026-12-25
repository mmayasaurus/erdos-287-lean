module
public import W498
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w499P : Nat := 722319467
def w499H : Nat := w499P^377
def w499N : Nat := 4*w499H
def w499Q : Nat := w499N-1
def w499U : Nat := 13590*(w499Q/5000)
private theorem w499BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w499BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w499BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w499BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w499BasePrime3463 : Nat.Prime 3463 := by norm_num
private theorem w499BasePrime722319467 : Nat.Prime 722319467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(19,1),(499,1),(3463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w499BasePrime2 | exact w499BasePrime11 | exact w499BasePrime19 | exact w499BasePrime499 | exact w499BasePrime3463
  · decide +kernel
theorem w499PrimeP : w499P.Prime := w499BasePrime722319467
theorem w499PrimeQ : w499Q.Prime :=
  companion_pair_pocklington w499P 377 w499Q w499N 3 11098 w499PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w499Window : intervalExcluded (w499Q+1) w499U :=
  prime_power_adjacent_window_both w499Q 0 w499P 376 w499Q w499U 2 10
    w499PrimeQ w499PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w499Complete : intervalExcluded 2 w499U :=
  intervalExcluded_join _ _ _ _ w498Complete w499Window (by decide +kernel)
theorem gap_at_least_three_w499 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w499U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w499Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w499PrimeQ
#print axioms w499Window
#print axioms gap_at_least_three_w499
end Erdos287
