module
public import W887
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w888P : Nat := 15240523
def w888H : Nat := w888P^475
def w888N : Nat := 6*w888H
def w888Q : Nat := w888N-1
def w888U : Nat := 13590*(w888Q/5000)
private theorem w888BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w888BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w888BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w888BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w888BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w888BasePrime15240523 : Nat.Prime 15240523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(37,1),(79,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w888BasePrime2 | exact w888BasePrime3 | exact w888BasePrime11 | exact w888BasePrime37 | exact w888BasePrime79
  · decide +kernel
theorem w888PrimeP : w888P.Prime := w888BasePrime15240523
theorem w888PrimeQ : w888Q.Prime :=
  companion_pair_pocklington w888P 475 w888Q w888N 4 11338 w888PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w888Window : intervalExcluded (w888Q+1) w888U :=
  prime_power_adjacent_window_both w888Q 0 w888P 474 w888Q w888U 2 16
    w888PrimeQ w888PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w888Complete : intervalExcluded 2 w888U :=
  intervalExcluded_join _ _ _ _ w887Complete w888Window (by decide +kernel)
theorem gap_at_least_three_w888 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w888U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w888Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w888PrimeQ
#print axioms w888Window
#print axioms gap_at_least_three_w888
end Erdos287
