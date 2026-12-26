module
public import W805
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w806P : Nat := 4713257
def w806H : Nat := w806P^509
def w806N : Nat := 6*w806H
def w806Q : Nat := w806N-1
def w806U : Nat := 13590*(w806Q/5000)
private theorem w806BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w806BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w806BasePrime1669 : Nat.Prime 1669 := by norm_num
private theorem w806BasePrime4713257 : Nat.Prime 4713257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(353,1),(1669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w806BasePrime2 | exact w806BasePrime353 | exact w806BasePrime1669
  · decide +kernel
theorem w806PrimeP : w806P.Prime := w806BasePrime4713257
theorem w806PrimeQ : w806Q.Prime :=
  companion_pair_pocklington w806P 509 w806Q w806N 4 11288 w806PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w806Window : intervalExcluded (w806Q+1) w806U :=
  prime_power_adjacent_window_both w806Q 0 w806P 508 w806Q w806U 2 16
    w806PrimeQ w806PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w806Complete : intervalExcluded 2 w806U :=
  intervalExcluded_join _ _ _ _ w805Complete w806Window (by decide +kernel)
theorem gap_at_least_three_w806 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w806U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w806Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w806PrimeQ
#print axioms w806Window
#print axioms gap_at_least_three_w806
end Erdos287
