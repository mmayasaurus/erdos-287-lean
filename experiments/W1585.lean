module
public import W1584
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1585P : Nat := 10721679721
def w1585H : Nat := w1585P^353
def w1585N : Nat := 8*w1585H
def w1585Q : Nat := w1585N-1
def w1585U : Nat := 13590*(w1585Q/5000)
private theorem w1585BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1585BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1585BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1585BasePrime82729 : Nat.Prime 82729 := by norm_num
private theorem w1585BasePrime8934733 : Nat.Prime 8934733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(82729,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1585BasePrime2 | exact w1585BasePrime3 | exact w1585BasePrime82729
  · decide +kernel
private theorem w1585BasePrime89347331 : Nat.Prime 89347331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(8934733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1585BasePrime2 | exact w1585BasePrime5 | exact w1585BasePrime8934733
  · decide +kernel
private theorem w1585BasePrime10721679721 : Nat.Prime 10721679721 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,3),(3,1),(5,1),(89347331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1585BasePrime2 | exact w1585BasePrime3 | exact w1585BasePrime5 | exact w1585BasePrime89347331
  · decide +kernel
theorem w1585PrimeP : w1585P.Prime := w1585BasePrime10721679721
theorem w1585PrimeQ : w1585Q.Prime :=
  companion_pair_pocklington w1585P 353 w1585Q w1585N 3 11766 w1585PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1585Window : intervalExcluded (w1585Q+1) w1585U :=
  prime_power_adjacent_window_both w1585Q 0 w1585P 352 w1585Q w1585U 2 21
    w1585PrimeQ w1585PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1585Complete : intervalExcluded 2 w1585U :=
  intervalExcluded_join _ _ _ _ w1584Complete w1585Window (by decide +kernel)
theorem gap_at_least_three_w1585 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1585U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1585Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1585PrimeQ
#print axioms w1585Window
#print axioms gap_at_least_three_w1585
end Erdos287
