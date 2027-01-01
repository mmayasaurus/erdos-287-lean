module
public import W1484
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1485P : Nat := 6411333937
def w1485H : Nat := w1485P^359
def w1485N : Nat := 6*w1485H
def w1485Q : Nat := w1485N-1
def w1485U : Nat := 13590*(w1485Q/5000)
private theorem w1485BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1485BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1485BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1485BasePrime2633 : Nat.Prime 2633 := by norm_num
private theorem w1485BasePrime7247 : Nat.Prime 7247 := by norm_num
private theorem w1485BasePrime6411333937 : Nat.Prime 6411333937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(7,1),(2633,1),(7247,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1485BasePrime2 | exact w1485BasePrime3 | exact w1485BasePrime7 | exact w1485BasePrime2633 | exact w1485BasePrime7247
  · decide +kernel
theorem w1485PrimeP : w1485P.Prime := w1485BasePrime6411333937
theorem w1485PrimeQ : w1485Q.Prime :=
  companion_pair_pocklington w1485P 359 w1485Q w1485N 3 11700 w1485PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1485Window : intervalExcluded (w1485Q+1) w1485U :=
  prime_power_adjacent_window_both w1485Q 0 w1485P 358 w1485Q w1485U 2 16
    w1485PrimeQ w1485PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1485Complete : intervalExcluded 2 w1485U :=
  intervalExcluded_join _ _ _ _ w1484Complete w1485Window (by decide +kernel)
theorem gap_at_least_three_w1485 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1485U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1485Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1485PrimeQ
#print axioms w1485Window
#print axioms gap_at_least_three_w1485
end Erdos287
