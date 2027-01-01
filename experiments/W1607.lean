module
public import W1606
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1607P : Nat := 16904086624169
def w1607H : Nat := w1607P^268
def w1607N : Nat := 8*w1607H
def w1607Q : Nat := w1607N-1
def w1607U : Nat := 13590*(w1607Q/5000)
private theorem w1607BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1607BasePrime9739 : Nat.Prime 9739 := by norm_num
private theorem w1607BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1607BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1607BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1607BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1607BasePrime373 : Nat.Prime 373 := by norm_num
private theorem w1607BasePrime1192109 : Nat.Prime 1192109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(47,1),(373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1607BasePrime2 | exact w1607BasePrime17 | exact w1607BasePrime47 | exact w1607BasePrime373
  · decide +kernel
private theorem w1607BasePrime216963839 : Nat.Prime 216963839 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(13,1),(1192109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1607BasePrime2 | exact w1607BasePrime7 | exact w1607BasePrime13 | exact w1607BasePrime1192109
  · decide +kernel
private theorem w1607BasePrime16904086624169 : Nat.Prime 16904086624169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(9739,1),(216963839,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1607BasePrime2 | exact w1607BasePrime9739 | exact w1607BasePrime216963839
  · decide +kernel
theorem w1607PrimeP : w1607P.Prime := w1607BasePrime16904086624169
theorem w1607PrimeQ : w1607Q.Prime :=
  companion_pair_pocklington w1607P 268 w1607Q w1607N 3 11781 w1607PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1607Window : intervalExcluded (w1607Q+1) w1607U :=
  prime_power_adjacent_window_both w1607Q 0 w1607P 267 w1607Q w1607U 2 21
    w1607PrimeQ w1607PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1607Complete : intervalExcluded 2 w1607U :=
  intervalExcluded_join _ _ _ _ w1606Complete w1607Window (by decide +kernel)
theorem gap_at_least_three_w1607 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1607U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1607Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1607PrimeQ
#print axioms w1607Window
#print axioms gap_at_least_three_w1607
end Erdos287
