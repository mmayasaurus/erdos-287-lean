module
public import W1137
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1138P : Nat := 7858483
def w1138H : Nat := w1138P^502
def w1138N : Nat := 6*w1138H
def w1138Q : Nat := w1138N-1
def w1138U : Nat := 13590*(w1138Q/5000)
private theorem w1138BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1138BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1138BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1138BasePrime11489 : Nat.Prime 11489 := by norm_num
private theorem w1138BasePrime1309747 : Nat.Prime 1309747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(11489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1138BasePrime2 | exact w1138BasePrime3 | exact w1138BasePrime19 | exact w1138BasePrime11489
  · decide +kernel
private theorem w1138BasePrime7858483 : Nat.Prime 7858483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(1309747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1138BasePrime2 | exact w1138BasePrime3 | exact w1138BasePrime1309747
  · decide +kernel
theorem w1138PrimeP : w1138P.Prime := w1138BasePrime7858483
theorem w1138PrimeQ : w1138Q.Prime :=
  companion_pair_pocklington w1138P 502 w1138Q w1138N 3 11503 w1138PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1138Window : intervalExcluded (w1138Q+1) w1138U :=
  prime_power_adjacent_window_both w1138Q 0 w1138P 501 w1138Q w1138U 2 16
    w1138PrimeQ w1138PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1138Complete : intervalExcluded 2 w1138U :=
  intervalExcluded_join _ _ _ _ w1137Complete w1138Window (by decide +kernel)
theorem gap_at_least_three_w1138 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1138U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1138Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1138PrimeQ
#print axioms w1138Window
#print axioms gap_at_least_three_w1138
end Erdos287
