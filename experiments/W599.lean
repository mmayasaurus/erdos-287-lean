module
public import W598
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w599P : Nat := 287929511011
def w599H : Nat := w599P^293
def w599N : Nat := 8*w599H
def w599Q : Nat := w599N-1
def w599U : Nat := 13590*(w599Q/5000)
private theorem w599BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w599BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w599BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w599BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w599BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w599BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w599BasePrime9491 : Nat.Prime 9491 := by norm_num
private theorem w599BasePrime287929511011 : Nat.Prime 287929511011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,1),(19,1),(113,1),(157,1),(9491,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w599BasePrime2 | exact w599BasePrime3 | exact w599BasePrime5 | exact w599BasePrime19 | exact w599BasePrime113 | exact w599BasePrime157 | exact w599BasePrime9491
  · decide +kernel
theorem w599PrimeP : w599P.Prime := w599BasePrime287929511011
theorem w599PrimeQ : w599Q.Prime :=
  companion_pair_pocklington w599P 293 w599Q w599N 3 11158 w599PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w599Window : intervalExcluded (w599Q+1) w599U :=
  prime_power_adjacent_window_both w599Q 0 w599P 292 w599Q w599U 2 21
    w599PrimeQ w599PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w599Complete : intervalExcluded 2 w599U :=
  intervalExcluded_join _ _ _ _ w598Complete w599Window (by decide +kernel)
theorem gap_at_least_three_w599 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w599U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w599Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w599PrimeQ
#print axioms w599Window
#print axioms gap_at_least_three_w599
end Erdos287
