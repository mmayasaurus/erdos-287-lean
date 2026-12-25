module
public import W622
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w623P : Nat := 24527807
def w623H : Nat := w623P^455
def w623N : Nat := 6*w623H
def w623Q : Nat := w623N-1
def w623U : Nat := 13590*(w623Q/5000)
private theorem w623BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w623BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w623BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w623BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w623BasePrime12263903 : Nat.Prime 12263903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(17,1),(227,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w623BasePrime2 | exact w623BasePrime7 | exact w623BasePrime17 | exact w623BasePrime227
  · decide +kernel
private theorem w623BasePrime24527807 : Nat.Prime 24527807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(12263903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w623BasePrime2 | exact w623BasePrime12263903
  · decide +kernel
theorem w623PrimeP : w623P.Prime := w623BasePrime24527807
theorem w623PrimeQ : w623Q.Prime :=
  companion_pair_pocklington w623P 455 w623Q w623N 3 11173 w623PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w623Window : intervalExcluded (w623Q+1) w623U :=
  prime_power_adjacent_window_both w623Q 0 w623P 454 w623Q w623U 2 16
    w623PrimeQ w623PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w623Complete : intervalExcluded 2 w623U :=
  intervalExcluded_join _ _ _ _ w622Complete w623Window (by decide +kernel)
theorem gap_at_least_three_w623 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w623U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w623Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w623PrimeQ
#print axioms w623Window
#print axioms gap_at_least_three_w623
end Erdos287
