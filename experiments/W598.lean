module
public import W597
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w598P : Nat := 9256873
def w598H : Nat := w598P^482
def w598N : Nat := 2*w598H
def w598Q : Nat := w598N-1
def w598U : Nat := 13590*(w598Q/5000)
private theorem w598BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w598BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w598BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w598BasePrime6323 : Nat.Prime 6323 := by norm_num
private theorem w598BasePrime9256873 : Nat.Prime 9256873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(61,1),(6323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w598BasePrime2 | exact w598BasePrime3 | exact w598BasePrime61 | exact w598BasePrime6323
  · decide +kernel
theorem w598PrimeP : w598P.Prime := w598BasePrime9256873
theorem w598PrimeQ : w598Q.Prime :=
  companion_pair_pocklington w598P 482 w598Q w598N 3 11157 w598PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w598Window : intervalExcluded (w598Q+1) w598U :=
  prime_power_adjacent_window_both w598Q 0 w598P 481 w598Q w598U 2 5
    w598PrimeQ w598PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w598Complete : intervalExcluded 2 w598U :=
  intervalExcluded_join _ _ _ _ w597Complete w598Window (by decide +kernel)
theorem gap_at_least_three_w598 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w598U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w598Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w598PrimeQ
#print axioms w598Window
#print axioms gap_at_least_three_w598
end Erdos287
