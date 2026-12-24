module
public import W271
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w272P : Nat := 1637962967
def w272H : Nat := w272P^358
def w272N : Nat := 6*w272H
def w272Q : Nat := w272N-1
def w272U : Nat := 13590*(w272Q/5000)
private theorem w272BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w272BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w272BasePrime2789 : Nat.Prime 2789 := by norm_num
private theorem w272BasePrime6829 : Nat.Prime 6829 := by norm_num
private theorem w272BasePrime1637962967 : Nat.Prime 1637962967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(43,1),(2789,1),(6829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w272BasePrime2 | exact w272BasePrime43 | exact w272BasePrime2789 | exact w272BasePrime6829
  · decide +kernel
theorem w272PrimeP : w272P.Prime := w272BasePrime1637962967
theorem w272PrimeQ : w272Q.Prime :=
  companion_pair_pocklington w272P 358 w272Q w272N 3 10962 w272PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w272Window : intervalExcluded (w272Q+1) w272U :=
  prime_power_adjacent_window_both w272Q 0 w272P 357 w272Q w272U 2 16
    w272PrimeQ w272PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w272Complete : intervalExcluded 2 w272U :=
  intervalExcluded_join _ _ _ _ w271Complete w272Window (by decide +kernel)
theorem gap_at_least_three_w272 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w272U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w272Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w272PrimeQ
#print axioms w272Window
#print axioms gap_at_least_three_w272
end Erdos287
