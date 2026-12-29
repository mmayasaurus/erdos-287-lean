module
public import W1305
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1306P : Nat := 63549692659
def w1306H : Nat := w1306P^323
def w1306N : Nat := 8*w1306H
def w1306Q : Nat := w1306N-1
def w1306U : Nat := 13590*(w1306Q/5000)
private theorem w1306BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1306BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1306BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1306BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1306BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1306BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1306BasePrime733 : Nat.Prime 733 := by norm_num
private theorem w1306BasePrime3530538481 : Nat.Prime 3530538481 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=26) (factorization:=[(2,4),(3,1),(5,1),(7,1),(47,1),(61,1),(733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1306BasePrime2 | exact w1306BasePrime3 | exact w1306BasePrime5 | exact w1306BasePrime7 | exact w1306BasePrime47 | exact w1306BasePrime61 | exact w1306BasePrime733
  · decide +kernel
private theorem w1306BasePrime63549692659 : Nat.Prime 63549692659 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(3530538481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1306BasePrime2 | exact w1306BasePrime3 | exact w1306BasePrime3530538481
  · decide +kernel
theorem w1306PrimeP : w1306P.Prime := w1306BasePrime63549692659
theorem w1306PrimeQ : w1306Q.Prime :=
  companion_pair_pocklington w1306P 323 w1306Q w1306N 4 11596 w1306PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1306Window : intervalExcluded (w1306Q+1) w1306U :=
  prime_power_adjacent_window_both w1306Q 0 w1306P 322 w1306Q w1306U 2 21
    w1306PrimeQ w1306PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1306Complete : intervalExcluded 2 w1306U :=
  intervalExcluded_join _ _ _ _ w1305Complete w1306Window (by decide +kernel)
theorem gap_at_least_three_w1306 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1306U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1306Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1306PrimeQ
#print axioms w1306Window
#print axioms gap_at_least_three_w1306
end Erdos287
