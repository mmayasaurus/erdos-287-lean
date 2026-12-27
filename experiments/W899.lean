module
public import W898
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w899P : Nat := 6946613
def w899H : Nat := w899P^499
def w899N : Nat := 6*w899H
def w899Q : Nat := w899N-1
def w899U : Nat := 13590*(w899Q/5000)
private theorem w899BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w899BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w899BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w899BasePrime8513 : Nat.Prime 8513 := by norm_num
private theorem w899BasePrime1736653 : Nat.Prime 1736653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(17,1),(8513,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w899BasePrime2 | exact w899BasePrime3 | exact w899BasePrime17 | exact w899BasePrime8513
  · decide +kernel
private theorem w899BasePrime6946613 : Nat.Prime 6946613 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1736653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w899BasePrime2 | exact w899BasePrime1736653
  · decide +kernel
theorem w899PrimeP : w899P.Prime := w899BasePrime6946613
theorem w899PrimeQ : w899Q.Prime :=
  companion_pair_pocklington w899P 499 w899Q w899N 4 11345 w899PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w899Window : intervalExcluded (w899Q+1) w899U :=
  prime_power_adjacent_window_both w899Q 0 w899P 498 w899Q w899U 2 16
    w899PrimeQ w899PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w899Complete : intervalExcluded 2 w899U :=
  intervalExcluded_join _ _ _ _ w898Complete w899Window (by decide +kernel)
theorem gap_at_least_three_w899 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w899U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w899Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w899PrimeQ
#print axioms w899Window
#print axioms gap_at_least_three_w899
end Erdos287
