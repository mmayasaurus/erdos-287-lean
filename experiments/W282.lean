module
public import W281
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w282P : Nat := 834612587
def w282H : Nat := w282P^370
def w282N : Nat := 6*w282H
def w282Q : Nat := w282N-1
def w282U : Nat := 13590*(w282Q/5000)
private theorem w282BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w282BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w282BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w282BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w282BasePrime6143 : Nat.Prime 6143 := by norm_num
private theorem w282BasePrime24547429 : Nat.Prime 24547429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(37,1),(6143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w282BasePrime2 | exact w282BasePrime3 | exact w282BasePrime37 | exact w282BasePrime6143
  · decide +kernel
private theorem w282BasePrime834612587 : Nat.Prime 834612587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(24547429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w282BasePrime2 | exact w282BasePrime17 | exact w282BasePrime24547429
  · decide +kernel
theorem w282PrimeP : w282P.Prime := w282BasePrime834612587
theorem w282PrimeQ : w282Q.Prime :=
  companion_pair_pocklington w282P 370 w282Q w282N 3 10970 w282PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w282Window : intervalExcluded (w282Q+1) w282U :=
  prime_power_adjacent_window_both w282Q 0 w282P 369 w282Q w282U 2 16
    w282PrimeQ w282PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w282Complete : intervalExcluded 2 w282U :=
  intervalExcluded_join _ _ _ _ w281Complete w282Window (by decide +kernel)
theorem gap_at_least_three_w282 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w282U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w282Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w282PrimeQ
#print axioms w282Window
#print axioms gap_at_least_three_w282
end Erdos287
