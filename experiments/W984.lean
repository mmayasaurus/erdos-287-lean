module
public import W983
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w984P : Nat := 1780201
def w984H : Nat := w984P^549
def w984N : Nat := 2*w984H
def w984Q : Nat := w984N-1
def w984U : Nat := 13590*(w984Q/5000)
private theorem w984BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w984BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w984BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w984BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w984BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w984BasePrime1780201 : Nat.Prime 1780201 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,2),(5,2),(23,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w984BasePrime2 | exact w984BasePrime3 | exact w984BasePrime5 | exact w984BasePrime23 | exact w984BasePrime43
  · decide +kernel
theorem w984PrimeP : w984P.Prime := w984BasePrime1780201
theorem w984PrimeQ : w984Q.Prime :=
  companion_pair_pocklington w984P 549 w984Q w984N 9 11402 w984PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w984Window : intervalExcluded (w984Q+1) w984U :=
  prime_power_adjacent_window_both w984Q 0 w984P 548 w984Q w984U 2 5
    w984PrimeQ w984PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w984Complete : intervalExcluded 2 w984U :=
  intervalExcluded_join _ _ _ _ w983Complete w984Window (by decide +kernel)
theorem gap_at_least_three_w984 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w984U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w984Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w984PrimeQ
#print axioms w984Window
#print axioms gap_at_least_three_w984
end Erdos287
