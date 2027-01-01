module
public import W1487
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1488P : Nat := 22829524717
def w1488H : Nat := w1488P^340
def w1488N : Nat := 2*w1488H
def w1488Q : Nat := w1488N-1
def w1488U : Nat := 13590*(w1488Q/5000)
private theorem w1488BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1488BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1488BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1488BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1488BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1488BasePrime1297 : Nat.Prime 1297 := by norm_num
private theorem w1488BasePrime46401473 : Nat.Prime 46401473 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(13,1),(43,1),(1297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1488BasePrime2 | exact w1488BasePrime13 | exact w1488BasePrime43 | exact w1488BasePrime1297
  · decide +kernel
private theorem w1488BasePrime22829524717 : Nat.Prime 22829524717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(41,1),(46401473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1488BasePrime2 | exact w1488BasePrime3 | exact w1488BasePrime41 | exact w1488BasePrime46401473
  · decide +kernel
theorem w1488PrimeP : w1488P.Prime := w1488BasePrime22829524717
theorem w1488PrimeQ : w1488Q.Prime :=
  companion_pair_pocklington w1488P 340 w1488Q w1488N 15 11702 w1488PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1488Window : intervalExcluded (w1488Q+1) w1488U :=
  prime_power_adjacent_window_both w1488Q 0 w1488P 339 w1488Q w1488U 2 5
    w1488PrimeQ w1488PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1488Complete : intervalExcluded 2 w1488U :=
  intervalExcluded_join _ _ _ _ w1487Complete w1488Window (by decide +kernel)
theorem gap_at_least_three_w1488 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1488U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1488Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1488PrimeQ
#print axioms w1488Window
#print axioms gap_at_least_three_w1488
end Erdos287
