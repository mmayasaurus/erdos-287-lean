module
public import W645
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w646P : Nat := 1868387
def w646H : Nat := w646P^537
def w646N : Nat := 4*w646H
def w646Q : Nat := w646N-1
def w646U : Nat := 13590*(w646Q/5000)
private theorem w646BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w646BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w646BasePrime71861 : Nat.Prime 71861 := by norm_num
private theorem w646BasePrime1868387 : Nat.Prime 1868387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(71861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w646BasePrime2 | exact w646BasePrime13 | exact w646BasePrime71861
  · decide +kernel
theorem w646PrimeP : w646P.Prime := w646BasePrime1868387
theorem w646PrimeQ : w646Q.Prime :=
  companion_pair_pocklington w646P 537 w646Q w646N 3 11191 w646PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w646Window : intervalExcluded (w646Q+1) w646U :=
  prime_power_adjacent_window_both w646Q 0 w646P 536 w646Q w646U 2 10
    w646PrimeQ w646PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w646Complete : intervalExcluded 2 w646U :=
  intervalExcluded_join _ _ _ _ w645Complete w646Window (by decide +kernel)
theorem gap_at_least_three_w646 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w646U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w646Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w646PrimeQ
#print axioms w646Window
#print axioms gap_at_least_three_w646
end Erdos287
