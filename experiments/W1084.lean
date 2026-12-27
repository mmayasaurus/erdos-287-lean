module
public import W1083
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1084P : Nat := 1508431619
def w1084H : Nat := w1084P^376
def w1084N : Nat := 8*w1084H
def w1084Q : Nat := w1084N-1
def w1084U : Nat := 13590*(w1084Q/5000)
private theorem w1084BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1084BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1084BasePrime589231 : Nat.Prime 589231 := by norm_num
private theorem w1084BasePrime5892311 : Nat.Prime 5892311 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=37) (factorization:=[(2,1),(5,1),(589231,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1084BasePrime2 | exact w1084BasePrime5 | exact w1084BasePrime589231
  · decide +kernel
private theorem w1084BasePrime754215809 : Nat.Prime 754215809 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(5892311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1084BasePrime2 | exact w1084BasePrime5892311
  · decide +kernel
private theorem w1084BasePrime1508431619 : Nat.Prime 1508431619 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(754215809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1084BasePrime2 | exact w1084BasePrime754215809
  · decide +kernel
theorem w1084PrimeP : w1084P.Prime := w1084BasePrime1508431619
theorem w1084PrimeQ : w1084Q.Prime :=
  companion_pair_pocklington w1084P 376 w1084Q w1084N 3 11469 w1084PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1084Window : intervalExcluded (w1084Q+1) w1084U :=
  prime_power_adjacent_window_both w1084Q 0 w1084P 375 w1084Q w1084U 2 21
    w1084PrimeQ w1084PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1084Complete : intervalExcluded 2 w1084U :=
  intervalExcluded_join _ _ _ _ w1083Complete w1084Window (by decide +kernel)
theorem gap_at_least_three_w1084 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1084U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1084Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1084PrimeQ
#print axioms w1084Window
#print axioms gap_at_least_three_w1084
end Erdos287
