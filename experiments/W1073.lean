module
public import W1072
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1073P : Nat := 1763588933
def w1073H : Nat := w1073P^373
def w1073N : Nat := 4*w1073H
def w1073Q : Nat := w1073N-1
def w1073U : Nat := 13590*(w1073Q/5000)
private theorem w1073BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1073BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1073BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1073BasePrime386413 : Nat.Prime 386413 := by norm_num
private theorem w1073BasePrime1763588933 : Nat.Prime 1763588933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(163,1),(386413,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1073BasePrime2 | exact w1073BasePrime7 | exact w1073BasePrime163 | exact w1073BasePrime386413
  · decide +kernel
theorem w1073PrimeP : w1073P.Prime := w1073BasePrime1763588933
theorem w1073PrimeQ : w1073Q.Prime :=
  companion_pair_pocklington w1073P 373 w1073Q w1073N 4 11461 w1073PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1073Window : intervalExcluded (w1073Q+1) w1073U :=
  prime_power_adjacent_window_both w1073Q 0 w1073P 372 w1073Q w1073U 2 10
    w1073PrimeQ w1073PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1073Complete : intervalExcluded 2 w1073U :=
  intervalExcluded_join _ _ _ _ w1072Complete w1073Window (by decide +kernel)
theorem gap_at_least_three_w1073 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1073U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1073Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1073PrimeQ
#print axioms w1073Window
#print axioms gap_at_least_three_w1073
end Erdos287
