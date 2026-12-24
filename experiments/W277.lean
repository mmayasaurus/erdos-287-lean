module
public import W276
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w277P : Nat := 18555373
def w277H : Nat := w277P^454
def w277N : Nat := 6*w277H
def w277Q : Nat := w277N-1
def w277U : Nat := 13590*(w277Q/5000)
private theorem w277BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w277BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w277BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w277BasePrime15619 : Nat.Prime 15619 := by norm_num
private theorem w277BasePrime18555373 : Nat.Prime 18555373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(11,1),(15619,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w277BasePrime2 | exact w277BasePrime3 | exact w277BasePrime11 | exact w277BasePrime15619
  · decide +kernel
theorem w277PrimeP : w277P.Prime := w277BasePrime18555373
theorem w277PrimeQ : w277Q.Prime :=
  companion_pair_pocklington w277P 454 w277Q w277N 3 10966 w277PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w277Window : intervalExcluded (w277Q+1) w277U :=
  prime_power_adjacent_window_both w277Q 0 w277P 453 w277Q w277U 2 16
    w277PrimeQ w277PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w277Complete : intervalExcluded 2 w277U :=
  intervalExcluded_join _ _ _ _ w276Complete w277Window (by decide +kernel)
theorem gap_at_least_three_w277 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w277U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w277Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w277PrimeQ
#print axioms w277Window
#print axioms gap_at_least_three_w277
end Erdos287
