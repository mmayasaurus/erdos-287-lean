module
public import W989
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w990P : Nat := 74689099
def w990H : Nat := w990P^436
def w990N : Nat := 2*w990H
def w990Q : Nat := w990N-1
def w990U : Nat := 13590*(w990Q/5000)
private theorem w990BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w990BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w990BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w990BasePrime282913 : Nat.Prime 282913 := by norm_num
private theorem w990BasePrime1131653 : Nat.Prime 1131653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(282913,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w990BasePrime2 | exact w990BasePrime282913
  · decide +kernel
private theorem w990BasePrime74689099 : Nat.Prime 74689099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(1131653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w990BasePrime2 | exact w990BasePrime3 | exact w990BasePrime11 | exact w990BasePrime1131653
  · decide +kernel
theorem w990PrimeP : w990P.Prime := w990BasePrime74689099
theorem w990PrimeQ : w990Q.Prime :=
  companion_pair_pocklington w990P 436 w990Q w990N 5 11406 w990PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w990Window : intervalExcluded (w990Q+1) w990U :=
  prime_power_adjacent_window_both w990Q 0 w990P 435 w990Q w990U 2 5
    w990PrimeQ w990PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w990Complete : intervalExcluded 2 w990U :=
  intervalExcluded_join _ _ _ _ w989Complete w990Window (by decide +kernel)
theorem gap_at_least_three_w990 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w990U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w990Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w990PrimeQ
#print axioms w990Window
#print axioms gap_at_least_three_w990
end Erdos287
