module
public import W1687
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1688P : Nat := 19849477
def w1688H : Nat := w1688P^488
def w1688N : Nat := 2*w1688H
def w1688Q : Nat := w1688N-1
def w1688U : Nat := 13590*(w1688Q/5000)
private theorem w1688BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1688BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1688BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1688BasePrime7451 : Nat.Prime 7451 := by norm_num
private theorem w1688BasePrime1654123 : Nat.Prime 1654123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(37,1),(7451,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1688BasePrime2 | exact w1688BasePrime3 | exact w1688BasePrime37 | exact w1688BasePrime7451
  · decide +kernel
private theorem w1688BasePrime19849477 : Nat.Prime 19849477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(1654123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1688BasePrime2 | exact w1688BasePrime3 | exact w1688BasePrime1654123
  · decide +kernel
theorem w1688PrimeP : w1688P.Prime := w1688BasePrime19849477
theorem w1688PrimeQ : w1688Q.Prime :=
  companion_pair_pocklington w1688P 488 w1688Q w1688N 5 11833 w1688PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1688Window : intervalExcluded (w1688Q+1) w1688U :=
  prime_power_adjacent_window_both w1688Q 0 w1688P 487 w1688Q w1688U 2 5
    w1688PrimeQ w1688PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1688Complete : intervalExcluded 2 w1688U :=
  intervalExcluded_join _ _ _ _ w1687Complete w1688Window (by decide +kernel)
theorem gap_at_least_three_w1688 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1688U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1688Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1688PrimeQ
#print axioms w1688Window
#print axioms gap_at_least_three_w1688
end Erdos287
