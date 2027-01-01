module
public import W1767
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1768P : Nat := 3550373
def w1768H : Nat := w1768P^546
def w1768N : Nat := 2*w1768H
def w1768Q : Nat := w1768N-1
def w1768U : Nat := 13590*(w1768Q/5000)
private theorem w1768BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1768BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1768BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1768BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1768BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1768BasePrime3550373 : Nat.Prime 3550373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(23,1),(37,1),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1768BasePrime2 | exact w1768BasePrime7 | exact w1768BasePrime23 | exact w1768BasePrime37 | exact w1768BasePrime149
  · decide +kernel
theorem w1768PrimeP : w1768P.Prime := w1768BasePrime3550373
theorem w1768PrimeQ : w1768Q.Prime :=
  companion_pair_pocklington w1768P 546 w1768Q w1768N 3 11883 w1768PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1768Window : intervalExcluded (w1768Q+1) w1768U :=
  prime_power_adjacent_window_both w1768Q 0 w1768P 545 w1768Q w1768U 2 5
    w1768PrimeQ w1768PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1768Complete : intervalExcluded 2 w1768U :=
  intervalExcluded_join _ _ _ _ w1767Complete w1768Window (by decide +kernel)
theorem gap_at_least_three_w1768 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1768U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1768Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1768PrimeQ
#print axioms w1768Window
#print axioms gap_at_least_three_w1768
end Erdos287
