module
public import W798
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w799P : Nat := 72429983
def w799H : Nat := w799P^432
def w799N : Nat := 2*w799H
def w799Q : Nat := w799N-1
def w799U : Nat := 13590*(w799Q/5000)
private theorem w799BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w799BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w799BasePrime264343 : Nat.Prime 264343 := by norm_num
private theorem w799BasePrime72429983 : Nat.Prime 72429983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(137,1),(264343,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w799BasePrime2 | exact w799BasePrime137 | exact w799BasePrime264343
  · decide +kernel
theorem w799PrimeP : w799P.Prime := w799BasePrime72429983
theorem w799PrimeQ : w799Q.Prime :=
  companion_pair_pocklington w799P 432 w799Q w799N 51 11282 w799PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w799Window : intervalExcluded (w799Q+1) w799U :=
  prime_power_adjacent_window_both w799Q 0 w799P 431 w799Q w799U 2 5
    w799PrimeQ w799PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w799Complete : intervalExcluded 2 w799U :=
  intervalExcluded_join _ _ _ _ w798Complete w799Window (by decide +kernel)
theorem gap_at_least_three_w799 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w799U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w799Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w799PrimeQ
#print axioms w799Window
#print axioms gap_at_least_three_w799
end Erdos287
