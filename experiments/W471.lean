module
public import W470
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w471P : Nat := 33066737329
def w471H : Nat := w471P^317
def w471N : Nat := 6*w471H
def w471Q : Nat := w471N-1
def w471U : Nat := 13590*(w471Q/5000)
private theorem w471BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w471BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w471BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w471BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w471BasePrime197957 : Nat.Prime 197957 := by norm_num
private theorem w471BasePrime688890361 : Nat.Prime 688890361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(5,1),(29,1),(197957,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w471BasePrime2 | exact w471BasePrime3 | exact w471BasePrime5 | exact w471BasePrime29 | exact w471BasePrime197957
  · decide +kernel
private theorem w471BasePrime33066737329 : Nat.Prime 33066737329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(688890361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w471BasePrime2 | exact w471BasePrime3 | exact w471BasePrime688890361
  · decide +kernel
theorem w471PrimeP : w471P.Prime := w471BasePrime33066737329
theorem w471PrimeQ : w471Q.Prime :=
  companion_pair_pocklington w471P 317 w471Q w471N 3 11082 w471PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w471Window : intervalExcluded (w471Q+1) w471U :=
  prime_power_adjacent_window_both w471Q 0 w471P 316 w471Q w471U 2 16
    w471PrimeQ w471PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w471Complete : intervalExcluded 2 w471U :=
  intervalExcluded_join _ _ _ _ w470Complete w471Window (by decide +kernel)
theorem gap_at_least_three_w471 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w471U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w471Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w471PrimeQ
#print axioms w471Window
#print axioms gap_at_least_three_w471
end Erdos287
