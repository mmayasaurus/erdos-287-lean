module
public import W1442
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1443P : Nat := 234690047
def w1443H : Nat := w1443P^420
def w1443N : Nat := 2*w1443H
def w1443Q : Nat := w1443N-1
def w1443U : Nat := 13590*(w1443Q/5000)
private theorem w1443BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1443BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1443BasePrime7933 : Nat.Prime 7933 := by norm_num
private theorem w1443BasePrime1364477 : Nat.Prime 1364477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(43,1),(7933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1443BasePrime2 | exact w1443BasePrime43 | exact w1443BasePrime7933
  · decide +kernel
private theorem w1443BasePrime117345023 : Nat.Prime 117345023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(43,1),(1364477,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1443BasePrime2 | exact w1443BasePrime43 | exact w1443BasePrime1364477
  · decide +kernel
private theorem w1443BasePrime234690047 : Nat.Prime 234690047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(117345023,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1443BasePrime2 | exact w1443BasePrime117345023
  · decide +kernel
theorem w1443PrimeP : w1443P.Prime := w1443BasePrime234690047
theorem w1443PrimeQ : w1443Q.Prime :=
  companion_pair_pocklington w1443P 420 w1443Q w1443N 15 11681 w1443PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1443Window : intervalExcluded (w1443Q+1) w1443U :=
  prime_power_adjacent_window_both w1443Q 0 w1443P 419 w1443Q w1443U 2 5
    w1443PrimeQ w1443PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1443Complete : intervalExcluded 2 w1443U :=
  intervalExcluded_join _ _ _ _ w1442Complete w1443Window (by decide +kernel)
theorem gap_at_least_three_w1443 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1443U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1443Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1443PrimeQ
#print axioms w1443Window
#print axioms gap_at_least_three_w1443
end Erdos287
