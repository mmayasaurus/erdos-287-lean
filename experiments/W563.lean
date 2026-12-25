module
public import W562
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w563P : Nat := 1267074159361
def w563H : Nat := w563P^277
def w563N : Nat := 2*w563H
def w563Q : Nat := w563N-1
def w563U : Nat := 13590*(w563Q/5000)
private theorem w563BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w563BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w563BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w563BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w563BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w563BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w563BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w563BasePrime4852459 : Nat.Prime 4852459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(13,1),(89,1),(233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w563BasePrime2 | exact w563BasePrime3 | exact w563BasePrime13 | exact w563BasePrime89 | exact w563BasePrime233
  · decide +kernel
private theorem w563BasePrime19409837 : Nat.Prime 19409837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4852459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w563BasePrime2 | exact w563BasePrime4852459
  · decide +kernel
private theorem w563BasePrime1267074159361 : Nat.Prime 1267074159361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,8),(3,1),(5,1),(17,1),(19409837,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w563BasePrime2 | exact w563BasePrime3 | exact w563BasePrime5 | exact w563BasePrime17 | exact w563BasePrime19409837
  · decide +kernel
theorem w563PrimeP : w563P.Prime := w563BasePrime1267074159361
theorem w563PrimeQ : w563Q.Prime :=
  companion_pair_pocklington w563P 277 w563Q w563N 5 11139 w563PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w563Window : intervalExcluded (w563Q+1) w563U :=
  prime_power_adjacent_window_both w563Q 0 w563P 276 w563Q w563U 2 5
    w563PrimeQ w563PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w563Complete : intervalExcluded 2 w563U :=
  intervalExcluded_join _ _ _ _ w562Complete w563Window (by decide +kernel)
theorem gap_at_least_three_w563 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w563U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w563Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w563PrimeQ
#print axioms w563Window
#print axioms gap_at_least_three_w563
end Erdos287
