module
public import W1539
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1540P : Nat := 30204571777
def w1540H : Nat := w1540P^337
def w1540N : Nat := 6*w1540H
def w1540Q : Nat := w1540N-1
def w1540U : Nat := 13590*(w1540Q/5000)
private theorem w1540BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1540BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1540BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1540BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1540BasePrime34499 : Nat.Prime 34499 := by norm_num
private theorem w1540BasePrime4139881 : Nat.Prime 4139881 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,3),(3,1),(5,1),(34499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1540BasePrime2 | exact w1540BasePrime3 | exact w1540BasePrime5 | exact w1540BasePrime34499
  · decide +kernel
private theorem w1540BasePrime30204571777 : Nat.Prime 30204571777 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,7),(3,1),(19,1),(4139881,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1540BasePrime2 | exact w1540BasePrime3 | exact w1540BasePrime19 | exact w1540BasePrime4139881
  · decide +kernel
theorem w1540PrimeP : w1540P.Prime := w1540BasePrime30204571777
theorem w1540PrimeQ : w1540Q.Prime :=
  companion_pair_pocklington w1540P 337 w1540Q w1540N 4 11736 w1540PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1540Window : intervalExcluded (w1540Q+1) w1540U :=
  prime_power_adjacent_window_both w1540Q 0 w1540P 336 w1540Q w1540U 2 16
    w1540PrimeQ w1540PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1540Complete : intervalExcluded 2 w1540U :=
  intervalExcluded_join _ _ _ _ w1539Complete w1540Window (by decide +kernel)
theorem gap_at_least_three_w1540 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1540U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1540Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1540PrimeQ
#print axioms w1540Window
#print axioms gap_at_least_three_w1540
end Erdos287
