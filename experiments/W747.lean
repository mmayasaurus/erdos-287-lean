module
public import W746
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w747P : Nat := 88654271
def w747H : Nat := w747P^426
def w747N : Nat := 2*w747H
def w747Q : Nat := w747N-1
def w747U : Nat := 13590*(w747Q/5000)
private theorem w747BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w747BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w747BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w747BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w747BasePrime6131 : Nat.Prime 6131 := by norm_num
private theorem w747BasePrime8865427 : Nat.Prime 8865427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(241,1),(6131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w747BasePrime2 | exact w747BasePrime3 | exact w747BasePrime241 | exact w747BasePrime6131
  · decide +kernel
private theorem w747BasePrime88654271 : Nat.Prime 88654271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(5,1),(8865427,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w747BasePrime2 | exact w747BasePrime5 | exact w747BasePrime8865427
  · decide +kernel
theorem w747PrimeP : w747P.Prime := w747BasePrime88654271
theorem w747PrimeQ : w747Q.Prime :=
  companion_pair_pocklington w747P 426 w747Q w747N 9 11250 w747PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w747Window : intervalExcluded (w747Q+1) w747U :=
  prime_power_adjacent_window_both w747Q 0 w747P 425 w747Q w747U 2 5
    w747PrimeQ w747PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w747Complete : intervalExcluded 2 w747U :=
  intervalExcluded_join _ _ _ _ w746Complete w747Window (by decide +kernel)
theorem gap_at_least_three_w747 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w747U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w747Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w747PrimeQ
#print axioms w747Window
#print axioms gap_at_least_three_w747
end Erdos287
