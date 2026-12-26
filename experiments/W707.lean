module
public import W706
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w707P : Nat := 21325589
def w707H : Nat := w707P^461
def w707N : Nat := 6*w707H
def w707Q : Nat := w707N-1
def w707U : Nat := 13590*(w707Q/5000)
private theorem w707BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w707BasePrime857 : Nat.Prime 857 := by norm_num
private theorem w707BasePrime6221 : Nat.Prime 6221 := by norm_num
private theorem w707BasePrime21325589 : Nat.Prime 21325589 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(857,1),(6221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w707BasePrime2 | exact w707BasePrime857 | exact w707BasePrime6221
  · decide +kernel
theorem w707PrimeP : w707P.Prime := w707BasePrime21325589
theorem w707PrimeQ : w707Q.Prime :=
  companion_pair_pocklington w707P 461 w707Q w707N 3 11228 w707PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w707Window : intervalExcluded (w707Q+1) w707U :=
  prime_power_adjacent_window_both w707Q 0 w707P 460 w707Q w707U 2 16
    w707PrimeQ w707PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w707Complete : intervalExcluded 2 w707U :=
  intervalExcluded_join _ _ _ _ w706Complete w707Window (by decide +kernel)
theorem gap_at_least_three_w707 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w707U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w707Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w707PrimeQ
#print axioms w707Window
#print axioms gap_at_least_three_w707
end Erdos287
