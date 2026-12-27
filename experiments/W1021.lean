module
public import W1020
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1021P : Nat := 378786863381
def w1021H : Nat := w1021P^297
def w1021N : Nat := 4*w1021H
def w1021Q : Nat := w1021N-1
def w1021U : Nat := 13590*(w1021Q/5000)
private theorem w1021BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1021BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1021BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1021BasePrime447527 : Nat.Prime 447527 := by norm_num
private theorem w1021BasePrime35802161 : Nat.Prime 35802161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(447527,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1021BasePrime2 | exact w1021BasePrime5 | exact w1021BasePrime447527
  · decide +kernel
private theorem w1021BasePrime378786863381 : Nat.Prime 378786863381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(23,2),(35802161,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1021BasePrime2 | exact w1021BasePrime5 | exact w1021BasePrime23 | exact w1021BasePrime35802161
  · decide +kernel
theorem w1021PrimeP : w1021P.Prime := w1021BasePrime378786863381
theorem w1021PrimeQ : w1021Q.Prime :=
  companion_pair_pocklington w1021P 297 w1021Q w1021N 3 11427 w1021PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1021Window : intervalExcluded (w1021Q+1) w1021U :=
  prime_power_adjacent_window_both w1021Q 0 w1021P 296 w1021Q w1021U 2 10
    w1021PrimeQ w1021PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1021Complete : intervalExcluded 2 w1021U :=
  intervalExcluded_join _ _ _ _ w1020Complete w1021Window (by decide +kernel)
theorem gap_at_least_three_w1021 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1021U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1021Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1021PrimeQ
#print axioms w1021Window
#print axioms gap_at_least_three_w1021
end Erdos287
