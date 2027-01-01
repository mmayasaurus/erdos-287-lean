module
public import W1523
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1524P : Nat := 9406513
def w1524H : Nat := w1524P^506
def w1524N : Nat := 6*w1524H
def w1524Q : Nat := w1524N-1
def w1524U : Nat := 13590*(w1524Q/5000)
private theorem w1524BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1524BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1524BasePrime65323 : Nat.Prime 65323 := by norm_num
private theorem w1524BasePrime9406513 : Nat.Prime 9406513 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(65323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1524BasePrime2 | exact w1524BasePrime3 | exact w1524BasePrime65323
  · decide +kernel
theorem w1524PrimeP : w1524P.Prime := w1524BasePrime9406513
theorem w1524PrimeQ : w1524Q.Prime :=
  companion_pair_pocklington w1524P 506 w1524Q w1524N 3 11726 w1524PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1524Window : intervalExcluded (w1524Q+1) w1524U :=
  prime_power_adjacent_window_both w1524Q 0 w1524P 505 w1524Q w1524U 2 16
    w1524PrimeQ w1524PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1524Complete : intervalExcluded 2 w1524U :=
  intervalExcluded_join _ _ _ _ w1523Complete w1524Window (by decide +kernel)
theorem gap_at_least_three_w1524 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1524U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1524Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1524PrimeQ
#print axioms w1524Window
#print axioms gap_at_least_three_w1524
end Erdos287
