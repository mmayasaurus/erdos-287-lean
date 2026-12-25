module
public import W388
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w389P : Nat := 10524067
def w389H : Nat := w389P^473
def w389N : Nat := 6*w389H
def w389Q : Nat := w389N-1
def w389U : Nat := 13590*(w389Q/5000)
private theorem w389BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w389BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w389BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w389BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w389BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w389BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w389BasePrime10524067 : Nat.Prime 10524067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(31,1),(59,1),(137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w389BasePrime2 | exact w389BasePrime3 | exact w389BasePrime7 | exact w389BasePrime31 | exact w389BasePrime59 | exact w389BasePrime137
  · decide +kernel
theorem w389PrimeP : w389P.Prime := w389BasePrime10524067
theorem w389PrimeQ : w389Q.Prime :=
  companion_pair_pocklington w389P 473 w389Q w389N 4 11038 w389PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w389Window : intervalExcluded (w389Q+1) w389U :=
  prime_power_adjacent_window_both w389Q 0 w389P 472 w389Q w389U 2 16
    w389PrimeQ w389PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w389Complete : intervalExcluded 2 w389U :=
  intervalExcluded_join _ _ _ _ w388Complete w389Window (by decide +kernel)
theorem gap_at_least_three_w389 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w389U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w389Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w389PrimeQ
#print axioms w389Window
#print axioms gap_at_least_three_w389
end Erdos287
