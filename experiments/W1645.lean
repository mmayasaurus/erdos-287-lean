module
public import W1644
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1645P : Nat := 5353541
def w1645H : Nat := w1645P^528
def w1645N : Nat := 2*w1645H
def w1645Q : Nat := w1645N-1
def w1645U : Nat := 13590*(w1645Q/5000)
private theorem w1645BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1645BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1645BasePrime267677 : Nat.Prime 267677 := by norm_num
private theorem w1645BasePrime5353541 : Nat.Prime 5353541 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(267677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1645BasePrime2 | exact w1645BasePrime5 | exact w1645BasePrime267677
  · decide +kernel
theorem w1645PrimeP : w1645P.Prime := w1645BasePrime5353541
theorem w1645PrimeQ : w1645Q.Prime :=
  companion_pair_pocklington w1645P 528 w1645Q w1645N 9 11804 w1645PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1645Window : intervalExcluded (w1645Q+1) w1645U :=
  prime_power_adjacent_window_both w1645Q 0 w1645P 527 w1645Q w1645U 2 5
    w1645PrimeQ w1645PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1645Complete : intervalExcluded 2 w1645U :=
  intervalExcluded_join _ _ _ _ w1644Complete w1645Window (by decide +kernel)
theorem gap_at_least_three_w1645 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1645U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1645Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1645PrimeQ
#print axioms w1645Window
#print axioms gap_at_least_three_w1645
end Erdos287
