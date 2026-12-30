module
public import W1320
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1321P : Nat := 3569483
def w1321H : Nat := w1321P^533
def w1321N : Nat := 6*w1321H
def w1321Q : Nat := w1321N-1
def w1321U : Nat := 13590*(w1321Q/5000)
private theorem w1321BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1321BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1321BasePrime254963 : Nat.Prime 254963 := by norm_num
private theorem w1321BasePrime3569483 : Nat.Prime 3569483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(254963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1321BasePrime2 | exact w1321BasePrime7 | exact w1321BasePrime254963
  · decide +kernel
theorem w1321PrimeP : w1321P.Prime := w1321BasePrime3569483
theorem w1321PrimeQ : w1321Q.Prime :=
  companion_pair_pocklington w1321P 533 w1321Q w1321N 3 11606 w1321PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1321Window : intervalExcluded (w1321Q+1) w1321U :=
  prime_power_adjacent_window_both w1321Q 0 w1321P 532 w1321Q w1321U 2 16
    w1321PrimeQ w1321PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1321Complete : intervalExcluded 2 w1321U :=
  intervalExcluded_join _ _ _ _ w1320Complete w1321Window (by decide +kernel)
theorem gap_at_least_three_w1321 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1321U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1321Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1321PrimeQ
#print axioms w1321Window
#print axioms gap_at_least_three_w1321
end Erdos287
