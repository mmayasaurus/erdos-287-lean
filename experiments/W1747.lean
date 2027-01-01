module
public import W1746
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1747P : Nat := 15166276478807
def w1747H : Nat := w1747P^271
def w1747N : Nat := 10*w1747H
def w1747Q : Nat := w1747N-1
def w1747U : Nat := 13590*(w1747Q/5000)
private theorem w1747BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1747BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1747BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1747BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1747BasePrime12713 : Nat.Prime 12713 := by norm_num
private theorem w1747BasePrime254257 : Nat.Prime 254257 := by norm_num
private theorem w1747BasePrime446066955259 : Nat.Prime 446066955259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(12713,1),(254257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1747BasePrime2 | exact w1747BasePrime3 | exact w1747BasePrime23 | exact w1747BasePrime12713 | exact w1747BasePrime254257
  · decide +kernel
private theorem w1747BasePrime15166276478807 : Nat.Prime 15166276478807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(446066955259,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1747BasePrime2 | exact w1747BasePrime17 | exact w1747BasePrime446066955259
  · decide +kernel
theorem w1747PrimeP : w1747P.Prime := w1747BasePrime15166276478807
theorem w1747PrimeQ : w1747Q.Prime :=
  companion_pair_pocklington w1747P 271 w1747Q w1747N 5 11871 w1747PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1747Window : intervalExcluded (w1747Q+1) w1747U :=
  prime_power_adjacent_window_both w1747Q 0 w1747P 270 w1747Q w1747U 2 27
    w1747PrimeQ w1747PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1747Complete : intervalExcluded 2 w1747U :=
  intervalExcluded_join _ _ _ _ w1746Complete w1747Window (by decide +kernel)
theorem gap_at_least_three_w1747 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1747U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1747Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1747PrimeQ
#print axioms w1747Window
#print axioms gap_at_least_three_w1747
end Erdos287
