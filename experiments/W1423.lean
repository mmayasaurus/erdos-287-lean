module
public import W1422
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1423P : Nat := 61453549
def w1423H : Nat := w1423P^451
def w1423N : Nat := 6*w1423H
def w1423Q : Nat := w1423N-1
def w1423U : Nat := 13590*(w1423Q/5000)
private theorem w1423BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1423BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1423BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1423BasePrime131311 : Nat.Prime 131311 := by norm_num
private theorem w1423BasePrime61453549 : Nat.Prime 61453549 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(13,1),(131311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1423BasePrime2 | exact w1423BasePrime3 | exact w1423BasePrime13 | exact w1423BasePrime131311
  · decide +kernel
theorem w1423PrimeP : w1423P.Prime := w1423BasePrime61453549
theorem w1423PrimeQ : w1423Q.Prime :=
  companion_pair_pocklington w1423P 451 w1423Q w1423N 3 11673 w1423PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1423Window : intervalExcluded (w1423Q+1) w1423U :=
  prime_power_adjacent_window_both w1423Q 0 w1423P 450 w1423Q w1423U 2 16
    w1423PrimeQ w1423PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1423Complete : intervalExcluded 2 w1423U :=
  intervalExcluded_join _ _ _ _ w1422Complete w1423Window (by decide +kernel)
theorem gap_at_least_three_w1423 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1423U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1423Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1423PrimeQ
#print axioms w1423Window
#print axioms gap_at_least_three_w1423
end Erdos287
