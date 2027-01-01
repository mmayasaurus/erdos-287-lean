module
public import W1623
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1624P : Nat := 77057609
def w1624H : Nat := w1624P^450
def w1624N : Nat := 2*w1624H
def w1624Q : Nat := w1624N-1
def w1624U : Nat := 13590*(w1624Q/5000)
private theorem w1624BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1624BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w1624BasePrime17293 : Nat.Prime 17293 := by norm_num
private theorem w1624BasePrime77057609 : Nat.Prime 77057609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(557,1),(17293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1624BasePrime2 | exact w1624BasePrime557 | exact w1624BasePrime17293
  · decide +kernel
theorem w1624PrimeP : w1624P.Prime := w1624BasePrime77057609
theorem w1624PrimeQ : w1624Q.Prime :=
  companion_pair_pocklington w1624P 450 w1624Q w1624N 21 11792 w1624PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1624Window : intervalExcluded (w1624Q+1) w1624U :=
  prime_power_adjacent_window_both w1624Q 0 w1624P 449 w1624Q w1624U 2 5
    w1624PrimeQ w1624PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1624Complete : intervalExcluded 2 w1624U :=
  intervalExcluded_join _ _ _ _ w1623Complete w1624Window (by decide +kernel)
theorem gap_at_least_three_w1624 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1624U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1624Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1624PrimeQ
#print axioms w1624Window
#print axioms gap_at_least_three_w1624
end Erdos287
