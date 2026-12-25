module
public import W563
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w564P : Nat := 20864477
def w564H : Nat := w564P^458
def w564N : Nat := 6*w564H
def w564Q : Nat := w564N-1
def w564U : Nat := 13590*(w564Q/5000)
private theorem w564BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w564BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w564BasePrime617 : Nat.Prime 617 := by norm_num
private theorem w564BasePrime1409 : Nat.Prime 1409 := by norm_num
private theorem w564BasePrime5216119 : Nat.Prime 5216119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(617,1),(1409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w564BasePrime2 | exact w564BasePrime3 | exact w564BasePrime617 | exact w564BasePrime1409
  · decide +kernel
private theorem w564BasePrime20864477 : Nat.Prime 20864477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5216119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w564BasePrime2 | exact w564BasePrime5216119
  · decide +kernel
theorem w564PrimeP : w564P.Prime := w564BasePrime20864477
theorem w564PrimeQ : w564Q.Prime :=
  companion_pair_pocklington w564P 458 w564Q w564N 3 11140 w564PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w564Window : intervalExcluded (w564Q+1) w564U :=
  prime_power_adjacent_window_both w564Q 0 w564P 457 w564Q w564U 2 16
    w564PrimeQ w564PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w564Complete : intervalExcluded 2 w564U :=
  intervalExcluded_join _ _ _ _ w563Complete w564Window (by decide +kernel)
theorem gap_at_least_three_w564 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w564U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w564Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w564PrimeQ
#print axioms w564Window
#print axioms gap_at_least_three_w564
end Erdos287
