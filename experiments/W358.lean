module
public import W357
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w358P : Nat := 1266281622703
def w358H : Nat := w358P^274
def w358N : Nat := 2*w358H
def w358Q : Nat := w358N-1
def w358U : Nat := 13590*(w358Q/5000)
private theorem w358BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w358BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w358BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w358BasePrime953 : Nat.Prime 953 := by norm_num
private theorem w358BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w358BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w358BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w358BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w358BasePrime2839171 : Nat.Prime 2839171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(17,1),(19,1),(293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w358BasePrime2 | exact w358BasePrime3 | exact w358BasePrime5 | exact w358BasePrime17 | exact w358BasePrime19 | exact w358BasePrime293
  · decide +kernel
private theorem w358BasePrime70348979039 : Nat.Prime 70348979039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(13,1),(953,1),(2839171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w358BasePrime2 | exact w358BasePrime13 | exact w358BasePrime953 | exact w358BasePrime2839171
  · decide +kernel
private theorem w358BasePrime1266281622703 : Nat.Prime 1266281622703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(70348979039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w358BasePrime2 | exact w358BasePrime3 | exact w358BasePrime70348979039
  · decide +kernel
theorem w358PrimeP : w358P.Prime := w358BasePrime1266281622703
theorem w358PrimeQ : w358Q.Prime :=
  companion_pair_pocklington w358P 274 w358Q w358N 3 11018 w358PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w358Window : intervalExcluded (w358Q+1) w358U :=
  prime_power_adjacent_window_both w358Q 0 w358P 273 w358Q w358U 2 5
    w358PrimeQ w358PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w358Complete : intervalExcluded 2 w358U :=
  intervalExcluded_join _ _ _ _ w357Complete w358Window (by decide +kernel)
theorem gap_at_least_three_w358 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w358U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w358Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w358PrimeQ
#print axioms w358Window
#print axioms gap_at_least_three_w358
end Erdos287
