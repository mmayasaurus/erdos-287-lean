module
public import W1291
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1292P : Nat := 89389091053127
def w1292H : Nat := w1292P^250
def w1292N : Nat := 6*w1292H
def w1292Q : Nat := w1292N-1
def w1292U : Nat := 13590*(w1292Q/5000)
private theorem w1292BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1292BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1292BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1292BasePrime397 : Nat.Prime 397 := by norm_num
private theorem w1292BasePrime1164799 : Nat.Prime 1164799 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(163,1),(397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1292BasePrime2 | exact w1292BasePrime3 | exact w1292BasePrime163 | exact w1292BasePrime397
  · decide +kernel
private theorem w1292BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1292BasePrime79279 : Nat.Prime 79279 := by norm_num
private theorem w1292BasePrime38371037 : Nat.Prime 38371037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,2),(79279,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1292BasePrime2 | exact w1292BasePrime11 | exact w1292BasePrime79279
  · decide +kernel
private theorem w1292BasePrime89389091053127 : Nat.Prime 89389091053127 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1164799,1),(38371037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1292BasePrime2 | exact w1292BasePrime1164799 | exact w1292BasePrime38371037
  · decide +kernel
theorem w1292PrimeP : w1292P.Prime := w1292BasePrime89389091053127
theorem w1292PrimeQ : w1292Q.Prime :=
  companion_pair_pocklington w1292P 250 w1292Q w1292N 3 11590 w1292PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1292Window : intervalExcluded (w1292Q+1) w1292U :=
  prime_power_adjacent_window_both w1292Q 0 w1292P 249 w1292Q w1292U 2 16
    w1292PrimeQ w1292PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1292Complete : intervalExcluded 2 w1292U :=
  intervalExcluded_join _ _ _ _ w1291Complete w1292Window (by decide +kernel)
theorem gap_at_least_three_w1292 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1292U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1292Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1292PrimeQ
#print axioms w1292Window
#print axioms gap_at_least_three_w1292
end Erdos287
