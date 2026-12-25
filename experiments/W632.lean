module
public import W631
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w632P : Nat := 48029759
def w632H : Nat := w632P^438
def w632N : Nat := 2*w632H
def w632Q : Nat := w632N-1
def w632U : Nat := 13590*(w632Q/5000)
private theorem w632BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w632BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w632BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w632BasePrime180563 : Nat.Prime 180563 := by norm_num
private theorem w632BasePrime48029759 : Nat.Prime 48029759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(7,1),(19,1),(180563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w632BasePrime2 | exact w632BasePrime7 | exact w632BasePrime19 | exact w632BasePrime180563
  · decide +kernel
theorem w632PrimeP : w632P.Prime := w632BasePrime48029759
theorem w632PrimeQ : w632Q.Prime :=
  companion_pair_pocklington w632P 438 w632Q w632N 27 11179 w632PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w632Window : intervalExcluded (w632Q+1) w632U :=
  prime_power_adjacent_window_both w632Q 0 w632P 437 w632Q w632U 2 5
    w632PrimeQ w632PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w632Complete : intervalExcluded 2 w632U :=
  intervalExcluded_join _ _ _ _ w631Complete w632Window (by decide +kernel)
theorem gap_at_least_three_w632 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w632U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w632Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w632PrimeQ
#print axioms w632Window
#print axioms gap_at_least_three_w632
end Erdos287
