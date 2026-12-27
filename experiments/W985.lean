module
public import W984
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w985P : Nat := 16206119
def w985H : Nat := w985P^476
def w985N : Nat := 2*w985H
def w985Q : Nat := w985N-1
def w985U : Nat := 13590*(w985Q/5000)
private theorem w985BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w985BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w985BasePrime261389 : Nat.Prime 261389 := by norm_num
private theorem w985BasePrime16206119 : Nat.Prime 16206119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(31,1),(261389,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w985BasePrime2 | exact w985BasePrime31 | exact w985BasePrime261389
  · decide +kernel
theorem w985PrimeP : w985P.Prime := w985BasePrime16206119
theorem w985PrimeQ : w985Q.Prime :=
  companion_pair_pocklington w985P 476 w985Q w985N 11 11403 w985PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w985Window : intervalExcluded (w985Q+1) w985U :=
  prime_power_adjacent_window_both w985Q 0 w985P 475 w985Q w985U 2 5
    w985PrimeQ w985PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w985Complete : intervalExcluded 2 w985U :=
  intervalExcluded_join _ _ _ _ w984Complete w985Window (by decide +kernel)
theorem gap_at_least_three_w985 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w985U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w985Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w985PrimeQ
#print axioms w985Window
#print axioms gap_at_least_three_w985
end Erdos287
