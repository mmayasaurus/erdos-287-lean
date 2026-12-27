module
public import W912
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w913P : Nat := 2667032739947
def w913H : Nat := w913P^275
def w913N : Nat := 10*w913H
def w913Q : Nat := w913N-1
def w913U : Nat := 13590*(w913Q/5000)
private theorem w913BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w913BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w913BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w913BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w913BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w913BasePrime51673 : Nat.Prime 51673 := by norm_num
private theorem w913BasePrime1756883 : Nat.Prime 1756883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(51673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w913BasePrime2 | exact w913BasePrime17 | exact w913BasePrime51673
  · decide +kernel
private theorem w913BasePrime221367259 : Nat.Prime 221367259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(7,1),(1756883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w913BasePrime2 | exact w913BasePrime3 | exact w913BasePrime7 | exact w913BasePrime1756883
  · decide +kernel
private theorem w913BasePrime885469037 : Nat.Prime 885469037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(221367259,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w913BasePrime2 | exact w913BasePrime221367259
  · decide +kernel
private theorem w913BasePrime5312814223 : Nat.Prime 5312814223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(885469037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w913BasePrime2 | exact w913BasePrime3 | exact w913BasePrime885469037
  · decide +kernel
private theorem w913BasePrime2667032739947 : Nat.Prime 2667032739947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(251,1),(5312814223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w913BasePrime2 | exact w913BasePrime251 | exact w913BasePrime5312814223
  · decide +kernel
theorem w913PrimeP : w913P.Prime := w913BasePrime2667032739947
theorem w913PrimeQ : w913Q.Prime :=
  companion_pair_pocklington w913P 275 w913Q w913N 6 11356 w913PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w913Window : intervalExcluded (w913Q+1) w913U :=
  prime_power_adjacent_window_both w913Q 0 w913P 274 w913Q w913U 2 27
    w913PrimeQ w913PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w913Complete : intervalExcluded 2 w913U :=
  intervalExcluded_join _ _ _ _ w912Complete w913Window (by decide +kernel)
theorem gap_at_least_three_w913 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w913U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w913Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w913PrimeQ
#print axioms w913Window
#print axioms gap_at_least_three_w913
end Erdos287
