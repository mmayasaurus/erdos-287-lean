module
public import W1602
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1603P : Nat := 1371993040861
def w1603H : Nat := w1603P^292
def w1603N : Nat := 8*w1603H
def w1603Q : Nat := w1603N-1
def w1603U : Nat := 13590*(w1603Q/5000)
private theorem w1603BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1603BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1603BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1603BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1603BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1603BasePrime1571 : Nat.Prime 1571 := by norm_num
private theorem w1603BasePrime6869 : Nat.Prime 6869 := by norm_num
private theorem w1603BasePrime1371993040861 : Nat.Prime 1371993040861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(5,1),(13,1),(163,1),(1571,1),(6869,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1603BasePrime2 | exact w1603BasePrime3 | exact w1603BasePrime5 | exact w1603BasePrime13 | exact w1603BasePrime163 | exact w1603BasePrime1571 | exact w1603BasePrime6869
  · decide +kernel
theorem w1603PrimeP : w1603P.Prime := w1603BasePrime1371993040861
theorem w1603PrimeQ : w1603Q.Prime :=
  companion_pair_pocklington w1603P 292 w1603Q w1603N 3 11778 w1603PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1603Window : intervalExcluded (w1603Q+1) w1603U :=
  prime_power_adjacent_window_both w1603Q 0 w1603P 291 w1603Q w1603U 2 21
    w1603PrimeQ w1603PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1603Complete : intervalExcluded 2 w1603U :=
  intervalExcluded_join _ _ _ _ w1602Complete w1603Window (by decide +kernel)
theorem gap_at_least_three_w1603 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1603U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1603Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1603PrimeQ
#print axioms w1603Window
#print axioms gap_at_least_three_w1603
end Erdos287
