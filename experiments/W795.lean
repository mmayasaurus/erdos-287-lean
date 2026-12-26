module
public import W794
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w795P : Nat := 9026203
def w795H : Nat := w795P^488
def w795N : Nat := 2*w795H
def w795Q : Nat := w795N-1
def w795U : Nat := 13590*(w795Q/5000)
private theorem w795BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w795BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w795BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w795BasePrime16903 : Nat.Prime 16903 := by norm_num
private theorem w795BasePrime9026203 : Nat.Prime 9026203 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(89,1),(16903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w795BasePrime2 | exact w795BasePrime3 | exact w795BasePrime89 | exact w795BasePrime16903
  · decide +kernel
theorem w795PrimeP : w795P.Prime := w795BasePrime9026203
theorem w795PrimeQ : w795Q.Prime :=
  companion_pair_pocklington w795P 488 w795Q w795N 5 11278 w795PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w795Window : intervalExcluded (w795Q+1) w795U :=
  prime_power_adjacent_window_both w795Q 0 w795P 487 w795Q w795U 2 5
    w795PrimeQ w795PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w795Complete : intervalExcluded 2 w795U :=
  intervalExcluded_join _ _ _ _ w794Complete w795Window (by decide +kernel)
theorem gap_at_least_three_w795 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w795U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w795Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w795PrimeQ
#print axioms w795Window
#print axioms gap_at_least_three_w795
end Erdos287
