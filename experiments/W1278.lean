module
public import W1277
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1278P : Nat := 2800531427173
def w1278H : Nat := w1278P^280
def w1278N : Nat := 8*w1278H
def w1278Q : Nat := w1278N-1
def w1278U : Nat := 13590*(w1278Q/5000)
private theorem w1278BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1278BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1278BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1278BasePrime2903 : Nat.Prime 2903 := by norm_num
private theorem w1278BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1278BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1278BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w1278BasePrime3495299 : Nat.Prime 3495299 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(43,1),(97,1),(419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1278BasePrime2 | exact w1278BasePrime43 | exact w1278BasePrime97 | exact w1278BasePrime419
  · decide +kernel
private theorem w1278BasePrime2800531427173 : Nat.Prime 2800531427173 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(23,1),(2903,1),(3495299,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1278BasePrime2 | exact w1278BasePrime3 | exact w1278BasePrime23 | exact w1278BasePrime2903 | exact w1278BasePrime3495299
  · decide +kernel
theorem w1278PrimeP : w1278P.Prime := w1278BasePrime2800531427173
theorem w1278PrimeQ : w1278Q.Prime :=
  companion_pair_pocklington w1278P 280 w1278Q w1278N 3 11582 w1278PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1278Window : intervalExcluded (w1278Q+1) w1278U :=
  prime_power_adjacent_window_both w1278Q 0 w1278P 279 w1278Q w1278U 2 21
    w1278PrimeQ w1278PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1278Complete : intervalExcluded 2 w1278U :=
  intervalExcluded_join _ _ _ _ w1277Complete w1278Window (by decide +kernel)
theorem gap_at_least_three_w1278 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1278U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1278Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1278PrimeQ
#print axioms w1278Window
#print axioms gap_at_least_three_w1278
end Erdos287
