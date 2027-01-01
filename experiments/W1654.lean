module
public import W1653
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1654P : Nat := 5898617
def w1654H : Nat := w1654P^525
def w1654N : Nat := 4*w1654H
def w1654Q : Nat := w1654N-1
def w1654U : Nat := 13590*(w1654Q/5000)
private theorem w1654BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1654BasePrime737327 : Nat.Prime 737327 := by norm_num
private theorem w1654BasePrime5898617 : Nat.Prime 5898617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(737327,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1654BasePrime2 | exact w1654BasePrime737327
  · decide +kernel
theorem w1654PrimeP : w1654P.Prime := w1654BasePrime5898617
theorem w1654PrimeQ : w1654Q.Prime :=
  companion_pair_pocklington w1654P 525 w1654Q w1654N 3 11812 w1654PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1654Window : intervalExcluded (w1654Q+1) w1654U :=
  prime_power_adjacent_window_both w1654Q 0 w1654P 524 w1654Q w1654U 2 10
    w1654PrimeQ w1654PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1654Complete : intervalExcluded 2 w1654U :=
  intervalExcluded_join _ _ _ _ w1653Complete w1654Window (by decide +kernel)
theorem gap_at_least_three_w1654 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1654U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1654Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1654PrimeQ
#print axioms w1654Window
#print axioms gap_at_least_three_w1654
end Erdos287
