module
public import W558
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w559P : Nat := 19335059
def w559H : Nat := w559P^460
def w559N : Nat := 2*w559H
def w559Q : Nat := w559N-1
def w559U : Nat := 13590*(w559Q/5000)
private theorem w559BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w559BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w559BasePrime92957 : Nat.Prime 92957 := by norm_num
private theorem w559BasePrime9667529 : Nat.Prime 9667529 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(13,1),(92957,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w559BasePrime2 | exact w559BasePrime13 | exact w559BasePrime92957
  · decide +kernel
private theorem w559BasePrime19335059 : Nat.Prime 19335059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(9667529,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w559BasePrime2 | exact w559BasePrime9667529
  · decide +kernel
theorem w559PrimeP : w559P.Prime := w559BasePrime19335059
theorem w559PrimeQ : w559Q.Prime :=
  companion_pair_pocklington w559P 460 w559Q w559N 5 11137 w559PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w559Window : intervalExcluded (w559Q+1) w559U :=
  prime_power_adjacent_window_both w559Q 0 w559P 459 w559Q w559U 2 5
    w559PrimeQ w559PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w559Complete : intervalExcluded 2 w559U :=
  intervalExcluded_join _ _ _ _ w558Complete w559Window (by decide +kernel)
theorem gap_at_least_three_w559 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w559U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w559Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w559PrimeQ
#print axioms w559Window
#print axioms gap_at_least_three_w559
end Erdos287
