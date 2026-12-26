module
public import W797
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w798P : Nat := 26252821006361
def w798H : Nat := w798P^253
def w798N : Nat := 4*w798H
def w798Q : Nat := w798N-1
def w798U : Nat := 13590*(w798Q/5000)
private theorem w798BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w798BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w798BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w798BasePrime6211 : Nat.Prime 6211 := by norm_num
private theorem w798BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w798BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w798BasePrime8128513 : Nat.Prime 8128513 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,11),(3,4),(7,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w798BasePrime2 | exact w798BasePrime3 | exact w798BasePrime7
  · decide +kernel
private theorem w798BasePrime26252821006361 : Nat.Prime 26252821006361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(13,1),(6211,1),(8128513,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w798BasePrime2 | exact w798BasePrime5 | exact w798BasePrime13 | exact w798BasePrime6211 | exact w798BasePrime8128513
  · decide +kernel
theorem w798PrimeP : w798P.Prime := w798BasePrime26252821006361
theorem w798PrimeQ : w798Q.Prime :=
  companion_pair_pocklington w798P 253 w798Q w798N 3 11282 w798PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w798Window : intervalExcluded (w798Q+1) w798U :=
  prime_power_adjacent_window_both w798Q 0 w798P 252 w798Q w798U 2 10
    w798PrimeQ w798PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w798Complete : intervalExcluded 2 w798U :=
  intervalExcluded_join _ _ _ _ w797Complete w798Window (by decide +kernel)
theorem gap_at_least_three_w798 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w798U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w798Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w798PrimeQ
#print axioms w798Window
#print axioms gap_at_least_three_w798
end Erdos287
