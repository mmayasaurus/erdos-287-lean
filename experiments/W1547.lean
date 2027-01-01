module
public import W1546
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1547P : Nat := 13768459
def w1547H : Nat := w1547P^495
def w1547N : Nat := 2*w1547H
def w1547Q : Nat := w1547N-1
def w1547U : Nat := 13590*(w1547Q/5000)
private theorem w1547BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1547BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1547BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1547BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w1547BasePrime919 : Nat.Prime 919 := by norm_num
private theorem w1547BasePrime13768459 : Nat.Prime 13768459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(11,1),(227,1),(919,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1547BasePrime2 | exact w1547BasePrime3 | exact w1547BasePrime11 | exact w1547BasePrime227 | exact w1547BasePrime919
  · decide +kernel
theorem w1547PrimeP : w1547P.Prime := w1547BasePrime13768459
theorem w1547PrimeQ : w1547Q.Prime :=
  companion_pair_pocklington w1547P 495 w1547Q w1547N 3 11741 w1547PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1547Window : intervalExcluded (w1547Q+1) w1547U :=
  prime_power_adjacent_window_both w1547Q 0 w1547P 494 w1547Q w1547U 2 5
    w1547PrimeQ w1547PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1547Complete : intervalExcluded 2 w1547U :=
  intervalExcluded_join _ _ _ _ w1546Complete w1547Window (by decide +kernel)
theorem gap_at_least_three_w1547 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1547U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1547Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1547PrimeQ
#print axioms w1547Window
#print axioms gap_at_least_three_w1547
end Erdos287
