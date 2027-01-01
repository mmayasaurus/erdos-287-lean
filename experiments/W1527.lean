module
public import W1526
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1527P : Nat := 2905403
def w1527H : Nat := w1527P^546
def w1527N : Nat := 6*w1527H
def w1527Q : Nat := w1527N-1
def w1527U : Nat := 13590*(w1527Q/5000)
private theorem w1527BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1527BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1527BasePrime85453 : Nat.Prime 85453 := by norm_num
private theorem w1527BasePrime2905403 : Nat.Prime 2905403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(85453,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1527BasePrime2 | exact w1527BasePrime17 | exact w1527BasePrime85453
  · decide +kernel
theorem w1527PrimeP : w1527P.Prime := w1527BasePrime2905403
theorem w1527PrimeQ : w1527Q.Prime :=
  companion_pair_pocklington w1527P 546 w1527Q w1527N 3 11727 w1527PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1527Window : intervalExcluded (w1527Q+1) w1527U :=
  prime_power_adjacent_window_both w1527Q 0 w1527P 545 w1527Q w1527U 2 16
    w1527PrimeQ w1527PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1527Complete : intervalExcluded 2 w1527U :=
  intervalExcluded_join _ _ _ _ w1526Complete w1527Window (by decide +kernel)
theorem gap_at_least_three_w1527 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1527U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1527Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1527PrimeQ
#print axioms w1527Window
#print axioms gap_at_least_three_w1527
end Erdos287
