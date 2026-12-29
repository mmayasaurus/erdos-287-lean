module
public import W1223
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1224P : Nat := 1138496213
def w1224H : Nat := w1224P^384
def w1224N : Nat := 2*w1224H
def w1224Q : Nat := w1224N-1
def w1224U : Nat := 13590*(w1224Q/5000)
private theorem w1224BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1224BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1224BasePrime8293 : Nat.Prime 8293 := by norm_num
private theorem w1224BasePrime4903 : Nat.Prime 4903 := by norm_num
private theorem w1224BasePrime1138496213 : Nat.Prime 1138496213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(8293,1),(4903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1224BasePrime2 | exact w1224BasePrime7 | exact w1224BasePrime8293 | exact w1224BasePrime4903
  · decide +kernel
theorem w1224PrimeP : w1224P.Prime := w1224BasePrime1138496213
theorem w1224PrimeQ : w1224Q.Prime :=
  companion_pair_pocklington w1224P 384 w1224Q w1224N 9 11555 w1224PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1224Window : intervalExcluded (w1224Q+1) w1224U :=
  prime_power_adjacent_window_both w1224Q 0 w1224P 383 w1224Q w1224U 2 5
    w1224PrimeQ w1224PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1224Complete : intervalExcluded 2 w1224U :=
  intervalExcluded_join _ _ _ _ w1223Complete w1224Window (by decide +kernel)
theorem gap_at_least_three_w1224 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1224U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1224Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1224PrimeQ
#print axioms w1224Window
#print axioms gap_at_least_three_w1224
end Erdos287
