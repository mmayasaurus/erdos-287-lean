module
public import W1053
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1054P : Nat := 2037287363
def w1054H : Nat := w1054P^370
def w1054N : Nat := 6*w1054H
def w1054Q : Nat := w1054N-1
def w1054U : Nat := 13590*(w1054Q/5000)
private theorem w1054BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1054BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1054BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1054BasePrime916871 : Nat.Prime 916871 := by norm_num
private theorem w1054BasePrime2037287363 : Nat.Prime 2037287363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(101,1),(916871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1054BasePrime2 | exact w1054BasePrime11 | exact w1054BasePrime101 | exact w1054BasePrime916871
  · decide +kernel
theorem w1054PrimeP : w1054P.Prime := w1054BasePrime2037287363
theorem w1054PrimeQ : w1054Q.Prime :=
  companion_pair_pocklington w1054P 370 w1054Q w1054N 3 11446 w1054PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1054Window : intervalExcluded (w1054Q+1) w1054U :=
  prime_power_adjacent_window_both w1054Q 0 w1054P 369 w1054Q w1054U 2 16
    w1054PrimeQ w1054PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1054Complete : intervalExcluded 2 w1054U :=
  intervalExcluded_join _ _ _ _ w1053Complete w1054Window (by decide +kernel)
theorem gap_at_least_three_w1054 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1054U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1054Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1054PrimeQ
#print axioms w1054Window
#print axioms gap_at_least_three_w1054
end Erdos287
