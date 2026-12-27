module
public import W899
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w900P : Nat := 212692847
def w900H : Nat := w900P^410
def w900N : Nat := 6*w900H
def w900Q : Nat := w900N-1
def w900U : Nat := 13590*(w900Q/5000)
private theorem w900BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w900BasePrime6781 : Nat.Prime 6781 := by norm_num
private theorem w900BasePrime15683 : Nat.Prime 15683 := by norm_num
private theorem w900BasePrime212692847 : Nat.Prime 212692847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(6781,1),(15683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w900BasePrime2 | exact w900BasePrime6781 | exact w900BasePrime15683
  · decide +kernel
theorem w900PrimeP : w900P.Prime := w900BasePrime212692847
theorem w900PrimeQ : w900Q.Prime :=
  companion_pair_pocklington w900P 410 w900Q w900N 3 11346 w900PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w900Window : intervalExcluded (w900Q+1) w900U :=
  prime_power_adjacent_window_both w900Q 0 w900P 409 w900Q w900U 2 16
    w900PrimeQ w900PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w900Complete : intervalExcluded 2 w900U :=
  intervalExcluded_join _ _ _ _ w899Complete w900Window (by decide +kernel)
theorem gap_at_least_three_w900 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w900U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w900Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w900PrimeQ
#print axioms w900Window
#print axioms gap_at_least_three_w900
end Erdos287
