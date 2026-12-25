module
public import W530
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w531P : Nat := 151015993
def w531H : Nat := w531P^409
def w531N : Nat := 6*w531H
def w531Q : Nat := w531N+1
def w531U : Nat := 13590*(w531N/5000)
private theorem w531BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w531BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w531BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w531BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w531BasePrime3557 : Nat.Prime 3557 := by norm_num
private theorem w531BasePrime151015993 : Nat.Prime 151015993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,1),(29,1),(61,1),(3557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w531BasePrime2 | exact w531BasePrime3 | exact w531BasePrime29 | exact w531BasePrime61 | exact w531BasePrime3557
  · decide +kernel
theorem w531PrimeP : w531P.Prime := w531BasePrime151015993
theorem w531PrimeQ : w531Q.Prime :=
  prime_power_pocklington_fast w531P 409 w531Q 2 w531PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w531Window : intervalExcluded (w531N+1) w531U :=
  prime_power_adjacent_window w531P 408 w531Q w531N w531U 16 2
    w531PrimeP w531PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w531Complete : intervalExcluded 2 w531U :=
  intervalExcluded_join _ _ _ _ w530Complete w531Window (by decide +kernel)
theorem gap_at_least_three_w531 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w531U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w531Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w531PrimeQ
#print axioms w531Window
#print axioms gap_at_least_three_w531
end Erdos287
