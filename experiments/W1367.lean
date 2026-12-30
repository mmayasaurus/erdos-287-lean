module
public import W1366
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1367P : Nat := 4819049
def w1367H : Nat := w1367P^524
def w1367N : Nat := 2*w1367H
def w1367Q : Nat := w1367N-1
def w1367U : Nat := 13590*(w1367Q/5000)
private theorem w1367BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1367BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1367BasePrime46337 : Nat.Prime 46337 := by norm_num
private theorem w1367BasePrime4819049 : Nat.Prime 4819049 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(46337,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1367BasePrime2 | exact w1367BasePrime13 | exact w1367BasePrime46337
  · decide +kernel
theorem w1367PrimeP : w1367P.Prime := w1367BasePrime4819049
theorem w1367PrimeQ : w1367Q.Prime :=
  companion_pair_pocklington w1367P 524 w1367Q w1367N 5 11635 w1367PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1367Window : intervalExcluded (w1367Q+1) w1367U :=
  prime_power_adjacent_window_both w1367Q 0 w1367P 523 w1367Q w1367U 2 5
    w1367PrimeQ w1367PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1367Complete : intervalExcluded 2 w1367U :=
  intervalExcluded_join _ _ _ _ w1366Complete w1367Window (by decide +kernel)
theorem gap_at_least_three_w1367 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1367U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1367Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1367PrimeQ
#print axioms w1367Window
#print axioms gap_at_least_three_w1367
end Erdos287
