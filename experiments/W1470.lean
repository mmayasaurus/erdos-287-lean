module
public import W1469
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1470P : Nat := 46149157949
def w1470H : Nat := w1470P^330
def w1470N : Nat := 2*w1470H
def w1470Q : Nat := w1470N-1
def w1470U : Nat := 13590*(w1470Q/5000)
private theorem w1470BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1470BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1470BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1470BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1470BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w1470BasePrime60404657 : Nat.Prime 60404657 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(13,2),(89,1),(251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1470BasePrime2 | exact w1470BasePrime13 | exact w1470BasePrime89 | exact w1470BasePrime251
  · decide +kernel
private theorem w1470BasePrime46149157949 : Nat.Prime 46149157949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(191,1),(60404657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1470BasePrime2 | exact w1470BasePrime191 | exact w1470BasePrime60404657
  · decide +kernel
theorem w1470PrimeP : w1470P.Prime := w1470BasePrime46149157949
theorem w1470PrimeQ : w1470Q.Prime :=
  companion_pair_pocklington w1470P 330 w1470Q w1470N 27 11693 w1470PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1470Window : intervalExcluded (w1470Q+1) w1470U :=
  prime_power_adjacent_window_both w1470Q 0 w1470P 329 w1470Q w1470U 2 5
    w1470PrimeQ w1470PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1470Complete : intervalExcluded 2 w1470U :=
  intervalExcluded_join _ _ _ _ w1469Complete w1470Window (by decide +kernel)
theorem gap_at_least_three_w1470 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1470U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1470Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1470PrimeQ
#print axioms w1470Window
#print axioms gap_at_least_three_w1470
end Erdos287
