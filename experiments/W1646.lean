module
public import W1645
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1646P : Nat := 420126323
def w1646H : Nat := w1646P^412
def w1646N : Nat := 2*w1646H
def w1646Q : Nat := w1646N-1
def w1646U : Nat := 13590*(w1646Q/5000)
private theorem w1646BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1646BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1646BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1646BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1646BasePrime88003 : Nat.Prime 88003 := by norm_num
private theorem w1646BasePrime420126323 : Nat.Prime 420126323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(11,1),(31,1),(88003,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1646BasePrime2 | exact w1646BasePrime7 | exact w1646BasePrime11 | exact w1646BasePrime31 | exact w1646BasePrime88003
  · decide +kernel
theorem w1646PrimeP : w1646P.Prime := w1646BasePrime420126323
theorem w1646PrimeQ : w1646Q.Prime :=
  companion_pair_pocklington w1646P 412 w1646Q w1646N 15 11805 w1646PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1646Window : intervalExcluded (w1646Q+1) w1646U :=
  prime_power_adjacent_window_both w1646Q 0 w1646P 411 w1646Q w1646U 2 5
    w1646PrimeQ w1646PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1646Complete : intervalExcluded 2 w1646U :=
  intervalExcluded_join _ _ _ _ w1645Complete w1646Window (by decide +kernel)
theorem gap_at_least_three_w1646 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1646U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1646Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1646PrimeQ
#print axioms w1646Window
#print axioms gap_at_least_three_w1646
end Erdos287
