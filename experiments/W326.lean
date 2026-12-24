module
public import W325
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w326P : Nat := 58840687
def w326H : Nat := w326P^426
def w326N : Nat := 2*w326H
def w326Q : Nat := w326N-1
def w326U : Nat := 13590*(w326Q/5000)
private theorem w326BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w326BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w326BasePrime181607 : Nat.Prime 181607 := by norm_num
private theorem w326BasePrime3268927 : Nat.Prime 3268927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(181607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w326BasePrime2 | exact w326BasePrime3 | exact w326BasePrime181607
  · decide +kernel
private theorem w326BasePrime58840687 : Nat.Prime 58840687 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(3268927,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w326BasePrime2 | exact w326BasePrime3 | exact w326BasePrime3268927
  · decide +kernel
theorem w326PrimeP : w326P.Prime := w326BasePrime58840687
theorem w326PrimeQ : w326Q.Prime :=
  companion_pair_pocklington w326P 426 w326Q w326N 3 10998 w326PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w326Window : intervalExcluded (w326Q+1) w326U :=
  prime_power_adjacent_window_both w326Q 0 w326P 425 w326Q w326U 2 5
    w326PrimeQ w326PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w326Complete : intervalExcluded 2 w326U :=
  intervalExcluded_join _ _ _ _ w325Complete w326Window (by decide +kernel)
theorem gap_at_least_three_w326 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w326U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w326Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w326PrimeQ
#print axioms w326Window
#print axioms gap_at_least_three_w326
end Erdos287
