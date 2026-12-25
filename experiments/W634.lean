module
public import W633
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w634P : Nat := 202993391
def w634H : Nat := w634P^405
def w634N : Nat := 4*w634H
def w634Q : Nat := w634N-1
def w634U : Nat := 13590*(w634Q/5000)
private theorem w634BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w634BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w634BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w634BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w634BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w634BasePrime1127741 : Nat.Prime 1127741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(113,1),(499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w634BasePrime2 | exact w634BasePrime5 | exact w634BasePrime113 | exact w634BasePrime499
  · decide +kernel
private theorem w634BasePrime20299339 : Nat.Prime 20299339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(1127741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w634BasePrime2 | exact w634BasePrime3 | exact w634BasePrime1127741
  · decide +kernel
private theorem w634BasePrime202993391 : Nat.Prime 202993391 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(5,1),(20299339,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w634BasePrime2 | exact w634BasePrime5 | exact w634BasePrime20299339
  · decide +kernel
theorem w634PrimeP : w634P.Prime := w634BasePrime202993391
theorem w634PrimeQ : w634Q.Prime :=
  companion_pair_pocklington w634P 405 w634Q w634N 3 11180 w634PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w634Window : intervalExcluded (w634Q+1) w634U :=
  prime_power_adjacent_window_both w634Q 0 w634P 404 w634Q w634U 2 10
    w634PrimeQ w634PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w634Complete : intervalExcluded 2 w634U :=
  intervalExcluded_join _ _ _ _ w633Complete w634Window (by decide +kernel)
theorem gap_at_least_three_w634 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w634U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w634Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w634PrimeQ
#print axioms w634Window
#print axioms gap_at_least_three_w634
end Erdos287
