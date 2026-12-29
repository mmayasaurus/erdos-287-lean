module
public import W1264
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1265P : Nat := 3947587429
def w1265H : Nat := w1265P^363
def w1265N : Nat := 2*w1265H
def w1265Q : Nat := w1265N-1
def w1265U : Nat := 13590*(w1265Q/5000)
private theorem w1265BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1265BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1265BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1265BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1265BasePrime234473 : Nat.Prime 234473 := by norm_num
private theorem w1265BasePrime3947587429 : Nat.Prime 3947587429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(23,1),(61,1),(234473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1265BasePrime2 | exact w1265BasePrime3 | exact w1265BasePrime23 | exact w1265BasePrime61 | exact w1265BasePrime234473
  · decide +kernel
theorem w1265PrimeP : w1265P.Prime := w1265BasePrime3947587429
theorem w1265PrimeQ : w1265Q.Prime :=
  companion_pair_pocklington w1265P 363 w1265Q w1265N 3 11574 w1265PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1265Window : intervalExcluded (w1265Q+1) w1265U :=
  prime_power_adjacent_window_both w1265Q 0 w1265P 362 w1265Q w1265U 2 5
    w1265PrimeQ w1265PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1265Complete : intervalExcluded 2 w1265U :=
  intervalExcluded_join _ _ _ _ w1264Complete w1265Window (by decide +kernel)
theorem gap_at_least_three_w1265 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1265U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1265Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1265PrimeQ
#print axioms w1265Window
#print axioms gap_at_least_three_w1265
end Erdos287
