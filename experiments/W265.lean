module
public import W264
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w265P : Nat := 202865231
def w265H : Nat := w265P^397
def w265N : Nat := 2*w265H
def w265Q : Nat := w265N+1
def w265U : Nat := 13590*(w265N/5000)
private theorem w265BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w265BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w265BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w265BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w265BasePrime13417 : Nat.Prime 13417 := by norm_num
private theorem w265BasePrime1127029 : Nat.Prime 1127029 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(13417,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w265BasePrime2 | exact w265BasePrime3 | exact w265BasePrime7 | exact w265BasePrime13417
  · decide +kernel
private theorem w265BasePrime20286523 : Nat.Prime 20286523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(1127029,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w265BasePrime2 | exact w265BasePrime3 | exact w265BasePrime1127029
  · decide +kernel
private theorem w265BasePrime202865231 : Nat.Prime 202865231 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,1),(5,1),(20286523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w265BasePrime2 | exact w265BasePrime5 | exact w265BasePrime20286523
  · decide +kernel
theorem w265PrimeP : w265P.Prime := w265BasePrime202865231
theorem w265PrimeQ : w265Q.Prime :=
  prime_power_pocklington_fast w265P 397 w265Q 2 w265PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w265Window : intervalExcluded (w265N+1) w265U :=
  prime_power_adjacent_window w265P 396 w265Q w265N w265U 5 2
    w265PrimeP w265PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w265Complete : intervalExcluded 2 w265U :=
  intervalExcluded_join _ _ _ _ w264Complete w265Window (by decide +kernel)
theorem gap_at_least_three_w265 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w265U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w265Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w265PrimeQ
#print axioms w265Window
#print axioms gap_at_least_three_w265
end Erdos287
