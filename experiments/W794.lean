module
public import W793
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w794P : Nat := 292230249763
def w794H : Nat := w794P^296
def w794N : Nat := 2*w794H
def w794Q : Nat := w794N-1
def w794U : Nat := 13590*(w794Q/5000)
private theorem w794BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w794BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w794BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w794BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w794BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w794BasePrime775163 : Nat.Prime 775163 := by norm_num
private theorem w794BasePrime4427731057 : Nat.Prime 4427731057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(7,1),(17,1),(775163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w794BasePrime2 | exact w794BasePrime3 | exact w794BasePrime7 | exact w794BasePrime17 | exact w794BasePrime775163
  · decide +kernel
private theorem w794BasePrime292230249763 : Nat.Prime 292230249763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(4427731057,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w794BasePrime2 | exact w794BasePrime3 | exact w794BasePrime11 | exact w794BasePrime4427731057
  · decide +kernel
theorem w794PrimeP : w794P.Prime := w794BasePrime292230249763
theorem w794PrimeQ : w794Q.Prime :=
  companion_pair_pocklington w794P 296 w794Q w794N 5 11277 w794PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w794Window : intervalExcluded (w794Q+1) w794U :=
  prime_power_adjacent_window_both w794Q 0 w794P 295 w794Q w794U 2 5
    w794PrimeQ w794PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w794Complete : intervalExcluded 2 w794U :=
  intervalExcluded_join _ _ _ _ w793Complete w794Window (by decide +kernel)
theorem gap_at_least_three_w794 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w794U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w794Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w794PrimeQ
#print axioms w794Window
#print axioms gap_at_least_three_w794
end Erdos287
