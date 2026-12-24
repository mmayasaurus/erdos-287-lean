module
public import W326
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w327P : Nat := 284523051499
def w327H : Nat := w327P^289
def w327N : Nat := 2*w327H
def w327Q : Nat := w327N-1
def w327U : Nat := 13590*(w327Q/5000)
private theorem w327BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w327BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w327BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w327BasePrime509 : Nat.Prime 509 := by norm_num
private theorem w327BasePrime138637 : Nat.Prime 138637 := by norm_num
private theorem w327BasePrime6774358369 : Nat.Prime 6774358369 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=53) (factorization:=[(2,5),(3,1),(509,1),(138637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w327BasePrime2 | exact w327BasePrime3 | exact w327BasePrime509 | exact w327BasePrime138637
  · decide +kernel
private theorem w327BasePrime284523051499 : Nat.Prime 284523051499 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(7,1),(6774358369,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w327BasePrime2 | exact w327BasePrime3 | exact w327BasePrime7 | exact w327BasePrime6774358369
  · decide +kernel
theorem w327PrimeP : w327P.Prime := w327BasePrime284523051499
theorem w327PrimeQ : w327Q.Prime :=
  companion_pair_pocklington w327P 289 w327Q w327N 3 10999 w327PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w327Window : intervalExcluded (w327Q+1) w327U :=
  prime_power_adjacent_window_both w327Q 0 w327P 288 w327Q w327U 2 5
    w327PrimeQ w327PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w327Complete : intervalExcluded 2 w327U :=
  intervalExcluded_join _ _ _ _ w326Complete w327Window (by decide +kernel)
theorem gap_at_least_three_w327 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w327U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w327Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w327PrimeQ
#print axioms w327Window
#print axioms gap_at_least_three_w327
end Erdos287
