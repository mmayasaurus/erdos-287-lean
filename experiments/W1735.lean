module
public import W1734
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1735P : Nat := 3517481497
def w1735H : Nat := w1735P^374
def w1735N : Nat := 8*w1735H
def w1735Q : Nat := w1735N-1
def w1735U : Nat := 13590*(w1735Q/5000)
private theorem w1735BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1735BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1735BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1735BasePrime593 : Nat.Prime 593 := by norm_num
private theorem w1735BasePrime2777 : Nat.Prime 2777 := by norm_num
private theorem w1735BasePrime3517481497 : Nat.Prime 3517481497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(89,1),(593,1),(2777,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1735BasePrime2 | exact w1735BasePrime3 | exact w1735BasePrime89 | exact w1735BasePrime593 | exact w1735BasePrime2777
  · decide +kernel
theorem w1735PrimeP : w1735P.Prime := w1735BasePrime3517481497
theorem w1735PrimeQ : w1735Q.Prime :=
  companion_pair_pocklington w1735P 374 w1735Q w1735N 4 11865 w1735PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1735Window : intervalExcluded (w1735Q+1) w1735U :=
  prime_power_adjacent_window_both w1735Q 0 w1735P 373 w1735Q w1735U 2 21
    w1735PrimeQ w1735PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1735Complete : intervalExcluded 2 w1735U :=
  intervalExcluded_join _ _ _ _ w1734Complete w1735Window (by decide +kernel)
theorem gap_at_least_three_w1735 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1735U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1735Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1735PrimeQ
#print axioms w1735Window
#print axioms gap_at_least_three_w1735
end Erdos287
