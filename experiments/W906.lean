module
public import W905
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w906P : Nat := 2300497
def w906H : Nat := w906P^537
def w906N : Nat := 2*w906H
def w906Q : Nat := w906N-1
def w906U : Nat := 13590*(w906Q/5000)
private theorem w906BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w906BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w906BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w906BasePrime4357 : Nat.Prime 4357 := by norm_num
private theorem w906BasePrime2300497 : Nat.Prime 2300497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(11,1),(4357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w906BasePrime2 | exact w906BasePrime3 | exact w906BasePrime11 | exact w906BasePrime4357
  · decide +kernel
theorem w906PrimeP : w906P.Prime := w906BasePrime2300497
theorem w906PrimeQ : w906Q.Prime :=
  companion_pair_pocklington w906P 537 w906Q w906N 3 11351 w906PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w906Window : intervalExcluded (w906Q+1) w906U :=
  prime_power_adjacent_window_both w906Q 0 w906P 536 w906Q w906U 2 5
    w906PrimeQ w906PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w906Complete : intervalExcluded 2 w906U :=
  intervalExcluded_join _ _ _ _ w905Complete w906Window (by decide +kernel)
theorem gap_at_least_three_w906 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w906U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w906Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w906PrimeQ
#print axioms w906Window
#print axioms gap_at_least_three_w906
end Erdos287
