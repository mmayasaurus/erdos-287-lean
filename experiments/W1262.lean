module
public import W1261
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1262P : Nat := 1242262741
def w1262H : Nat := w1262P^383
def w1262N : Nat := 2*w1262H
def w1262Q : Nat := w1262N-1
def w1262U : Nat := 13590*(w1262Q/5000)
private theorem w1262BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1262BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1262BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1262BasePrime431 : Nat.Prime 431 := by norm_num
private theorem w1262BasePrime24019 : Nat.Prime 24019 := by norm_num
private theorem w1262BasePrime20704379 : Nat.Prime 20704379 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(431,1),(24019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1262BasePrime2 | exact w1262BasePrime431 | exact w1262BasePrime24019
  · decide +kernel
private theorem w1262BasePrime1242262741 : Nat.Prime 1242262741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(20704379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1262BasePrime2 | exact w1262BasePrime3 | exact w1262BasePrime5 | exact w1262BasePrime20704379
  · decide +kernel
theorem w1262PrimeP : w1262P.Prime := w1262BasePrime1242262741
theorem w1262PrimeQ : w1262Q.Prime :=
  companion_pair_pocklington w1262P 383 w1262Q w1262N 9 11573 w1262PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1262Window : intervalExcluded (w1262Q+1) w1262U :=
  prime_power_adjacent_window_both w1262Q 0 w1262P 382 w1262Q w1262U 2 5
    w1262PrimeQ w1262PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1262Complete : intervalExcluded 2 w1262U :=
  intervalExcluded_join _ _ _ _ w1261Complete w1262Window (by decide +kernel)
theorem gap_at_least_three_w1262 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1262U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1262Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1262PrimeQ
#print axioms w1262Window
#print axioms gap_at_least_three_w1262
end Erdos287
