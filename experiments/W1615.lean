module
public import W1614
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1615P : Nat := 4508297
def w1615H : Nat := w1615P^533
def w1615N : Nat := 4*w1615H
def w1615Q : Nat := w1615N-1
def w1615U : Nat := 13590*(w1615Q/5000)
private theorem w1615BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1615BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1615BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1615BasePrime647 : Nat.Prime 647 := by norm_num
private theorem w1615BasePrime4508297 : Nat.Prime 4508297 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(67,1),(647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1615BasePrime2 | exact w1615BasePrime13 | exact w1615BasePrime67 | exact w1615BasePrime647
  · decide +kernel
theorem w1615PrimeP : w1615P.Prime := w1615BasePrime4508297
theorem w1615PrimeQ : w1615Q.Prime :=
  companion_pair_pocklington w1615P 533 w1615Q w1615N 3 11785 w1615PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1615Window : intervalExcluded (w1615Q+1) w1615U :=
  prime_power_adjacent_window_both w1615Q 0 w1615P 532 w1615Q w1615U 2 10
    w1615PrimeQ w1615PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1615Complete : intervalExcluded 2 w1615U :=
  intervalExcluded_join _ _ _ _ w1614Complete w1615Window (by decide +kernel)
theorem gap_at_least_three_w1615 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1615U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1615Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1615PrimeQ
#print axioms w1615Window
#print axioms gap_at_least_three_w1615
end Erdos287
