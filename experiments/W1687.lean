module
public import W1686
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1687P : Nat := 2545605126997
def w1687H : Nat := w1687P^287
def w1687N : Nat := 6*w1687H
def w1687Q : Nat := w1687N-1
def w1687U : Nat := 13590*(w1687Q/5000)
private theorem w1687BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1687BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1687BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1687BasePrime367 : Nat.Prime 367 := by norm_num
private theorem w1687BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1687BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1687BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1687BasePrime593 : Nat.Prime 593 := by norm_num
private theorem w1687BasePrime1773071 : Nat.Prime 1773071 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=22) (factorization:=[(2,1),(5,1),(13,1),(23,1),(593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1687BasePrime2 | exact w1687BasePrime5 | exact w1687BasePrime13 | exact w1687BasePrime23 | exact w1687BasePrime593
  · decide +kernel
private theorem w1687BasePrime212133760583 : Nat.Prime 212133760583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(163,1),(367,1),(1773071,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1687BasePrime2 | exact w1687BasePrime163 | exact w1687BasePrime367 | exact w1687BasePrime1773071
  · decide +kernel
private theorem w1687BasePrime2545605126997 : Nat.Prime 2545605126997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(212133760583,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1687BasePrime2 | exact w1687BasePrime3 | exact w1687BasePrime212133760583
  · decide +kernel
theorem w1687PrimeP : w1687P.Prime := w1687BasePrime2545605126997
theorem w1687PrimeQ : w1687Q.Prime :=
  companion_pair_pocklington w1687P 287 w1687Q w1687N 3 11832 w1687PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1687Window : intervalExcluded (w1687Q+1) w1687U :=
  prime_power_adjacent_window_both w1687Q 0 w1687P 286 w1687Q w1687U 2 16
    w1687PrimeQ w1687PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1687Complete : intervalExcluded 2 w1687U :=
  intervalExcluded_join _ _ _ _ w1686Complete w1687Window (by decide +kernel)
theorem gap_at_least_three_w1687 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1687U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1687Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1687PrimeQ
#print axioms w1687Window
#print axioms gap_at_least_three_w1687
end Erdos287
