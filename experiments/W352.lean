module
public import W351
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w352P : Nat := 67973072227
def w352H : Nat := w352P^306
def w352N : Nat := 6*w352H
def w352Q : Nat := w352N-1
def w352U : Nat := 13590*(w352Q/5000)
private theorem w352BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w352BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w352BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w352BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w352BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w352BasePrime99089 : Nat.Prime 99089 := by norm_num
private theorem w352BasePrime11328845371 : Nat.Prime 11328845371 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(37,1),(103,1),(99089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w352BasePrime2 | exact w352BasePrime3 | exact w352BasePrime5 | exact w352BasePrime37 | exact w352BasePrime103 | exact w352BasePrime99089
  · decide +kernel
private theorem w352BasePrime67973072227 : Nat.Prime 67973072227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11328845371,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w352BasePrime2 | exact w352BasePrime3 | exact w352BasePrime11328845371
  · decide +kernel
theorem w352PrimeP : w352P.Prime := w352BasePrime67973072227
theorem w352PrimeQ : w352Q.Prime :=
  companion_pair_pocklington w352P 306 w352Q w352N 3 11015 w352PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w352Window : intervalExcluded (w352Q+1) w352U :=
  prime_power_adjacent_window_both w352Q 0 w352P 305 w352Q w352U 2 16
    w352PrimeQ w352PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w352Complete : intervalExcluded 2 w352U :=
  intervalExcluded_join _ _ _ _ w351Complete w352Window (by decide +kernel)
theorem gap_at_least_three_w352 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w352U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w352Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w352PrimeQ
#print axioms w352Window
#print axioms gap_at_least_three_w352
end Erdos287
