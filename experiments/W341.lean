module
public import W340
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w341P : Nat := 423557137
def w341H : Nat := w341P^384
def w341N : Nat := 2*w341H
def w341Q : Nat := w341N-1
def w341U : Nat := 13590*(w341Q/5000)
private theorem w341BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w341BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w341BasePrime433 : Nat.Prime 433 := by norm_num
private theorem w341BasePrime6793 : Nat.Prime 6793 := by norm_num
private theorem w341BasePrime423557137 : Nat.Prime 423557137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(433,1),(6793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w341BasePrime2 | exact w341BasePrime3 | exact w341BasePrime433 | exact w341BasePrime6793
  · decide +kernel
theorem w341PrimeP : w341P.Prime := w341BasePrime423557137
theorem w341PrimeQ : w341Q.Prime :=
  companion_pair_pocklington w341P 384 w341Q w341N 9 11007 w341PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w341Window : intervalExcluded (w341Q+1) w341U :=
  prime_power_adjacent_window_both w341Q 0 w341P 383 w341Q w341U 2 5
    w341PrimeQ w341PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w341Complete : intervalExcluded 2 w341U :=
  intervalExcluded_join _ _ _ _ w340Complete w341Window (by decide +kernel)
theorem gap_at_least_three_w341 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w341U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w341Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w341PrimeQ
#print axioms w341Window
#print axioms gap_at_least_three_w341
end Erdos287
