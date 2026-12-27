module
public import W1102
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1103P : Nat := 3584137
def w1103H : Nat := w1103P^527
def w1103N : Nat := 6*w1103H
def w1103Q : Nat := w1103N-1
def w1103U : Nat := 13590*(w1103Q/5000)
private theorem w1103BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1103BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1103BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1103BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1103BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1103BasePrime3584137 : Nat.Prime 3584137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(23,1),(43,1),(151,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1103BasePrime2 | exact w1103BasePrime3 | exact w1103BasePrime23 | exact w1103BasePrime43 | exact w1103BasePrime151
  · decide +kernel
theorem w1103PrimeP : w1103P.Prime := w1103BasePrime3584137
theorem w1103PrimeQ : w1103Q.Prime :=
  companion_pair_pocklington w1103P 527 w1103Q w1103N 3 11479 w1103PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1103Window : intervalExcluded (w1103Q+1) w1103U :=
  prime_power_adjacent_window_both w1103Q 0 w1103P 526 w1103Q w1103U 2 16
    w1103PrimeQ w1103PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1103Complete : intervalExcluded 2 w1103U :=
  intervalExcluded_join _ _ _ _ w1102Complete w1103Window (by decide +kernel)
theorem gap_at_least_three_w1103 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1103U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1103Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1103PrimeQ
#print axioms w1103Window
#print axioms gap_at_least_three_w1103
end Erdos287
