module
public import W937
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w938P : Nat := 3218872343
def w938H : Nat := w938P^360
def w938N : Nat := 2*w938H
def w938Q : Nat := w938N-1
def w938U : Nat := 13590*(w938Q/5000)
private theorem w938BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w938BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w938BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w938BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w938BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w938BasePrime347 : Nat.Prime 347 := by norm_num
private theorem w938BasePrime7928257 : Nat.Prime 7928257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(7,1),(17,1),(347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w938BasePrime2 | exact w938BasePrime3 | exact w938BasePrime7 | exact w938BasePrime17 | exact w938BasePrime347
  · decide +kernel
private theorem w938BasePrime3218872343 : Nat.Prime 3218872343 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(29,1),(7928257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w938BasePrime2 | exact w938BasePrime7 | exact w938BasePrime29 | exact w938BasePrime7928257
  · decide +kernel
theorem w938PrimeP : w938P.Prime := w938BasePrime3218872343
theorem w938PrimeQ : w938Q.Prime :=
  companion_pair_pocklington w938P 360 w938Q w938N 45 11373 w938PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w938Window : intervalExcluded (w938Q+1) w938U :=
  prime_power_adjacent_window_both w938Q 0 w938P 359 w938Q w938U 2 5
    w938PrimeQ w938PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w938Complete : intervalExcluded 2 w938U :=
  intervalExcluded_join _ _ _ _ w937Complete w938Window (by decide +kernel)
theorem gap_at_least_three_w938 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w938U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w938Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w938PrimeQ
#print axioms w938Window
#print axioms gap_at_least_three_w938
end Erdos287
