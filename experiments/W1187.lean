module
public import W1186
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1187P : Nat := 52534206893269
def w1187H : Nat := w1187P^253
def w1187N : Nat := 2*w1187H
def w1187Q : Nat := w1187N-1
def w1187U : Nat := 13590*(w1187Q/5000)
private theorem w1187BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1187BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1187BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1187BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1187BasePrime3323 : Nat.Prime 3323 := by norm_num
private theorem w1187BasePrime6661 : Nat.Prime 6661 := by norm_num
private theorem w1187BasePrime132807019 : Nat.Prime 132807019 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(3323,1),(6661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1187BasePrime2 | exact w1187BasePrime3 | exact w1187BasePrime3323 | exact w1187BasePrime6661
  · decide +kernel
private theorem w1187BasePrime35592281093 : Nat.Prime 35592281093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(67,1),(132807019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1187BasePrime2 | exact w1187BasePrime67 | exact w1187BasePrime132807019
  · decide +kernel
private theorem w1187BasePrime52534206893269 : Nat.Prime 52534206893269 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(41,1),(35592281093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1187BasePrime2 | exact w1187BasePrime3 | exact w1187BasePrime41 | exact w1187BasePrime35592281093
  · decide +kernel
theorem w1187PrimeP : w1187P.Prime := w1187BasePrime52534206893269
theorem w1187PrimeQ : w1187Q.Prime :=
  companion_pair_pocklington w1187P 253 w1187Q w1187N 3 11534 w1187PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1187Window : intervalExcluded (w1187Q+1) w1187U :=
  prime_power_adjacent_window_both w1187Q 0 w1187P 252 w1187Q w1187U 2 5
    w1187PrimeQ w1187PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1187Complete : intervalExcluded 2 w1187U :=
  intervalExcluded_join _ _ _ _ w1186Complete w1187Window (by decide +kernel)
theorem gap_at_least_three_w1187 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1187U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1187Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1187PrimeQ
#print axioms w1187Window
#print axioms gap_at_least_three_w1187
end Erdos287
