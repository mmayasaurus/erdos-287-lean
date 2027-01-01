module
public import W1466
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1467P : Nat := 3663163952731
def w1467H : Nat := w1467P^280
def w1467N : Nat := 8*w1467H
def w1467Q : Nat := w1467N-1
def w1467U : Nat := 13590*(w1467Q/5000)
private theorem w1467BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1467BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1467BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1467BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1467BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w1467BasePrime601 : Nat.Prime 601 := by norm_num
private theorem w1467BasePrime829 : Nat.Prime 829 := by norm_num
private theorem w1467BasePrime3663163952731 : Nat.Prime 3663163952731 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,4),(5,1),(29,1),(313,1),(601,1),(829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1467BasePrime2 | exact w1467BasePrime3 | exact w1467BasePrime5 | exact w1467BasePrime29 | exact w1467BasePrime313 | exact w1467BasePrime601 | exact w1467BasePrime829
  · decide +kernel
theorem w1467PrimeP : w1467P.Prime := w1467BasePrime3663163952731
theorem w1467PrimeQ : w1467Q.Prime :=
  companion_pair_pocklington w1467P 280 w1467Q w1467N 3 11691 w1467PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1467Window : intervalExcluded (w1467Q+1) w1467U :=
  prime_power_adjacent_window_both w1467Q 0 w1467P 279 w1467Q w1467U 2 21
    w1467PrimeQ w1467PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1467Complete : intervalExcluded 2 w1467U :=
  intervalExcluded_join _ _ _ _ w1466Complete w1467Window (by decide +kernel)
theorem gap_at_least_three_w1467 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1467U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1467Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1467PrimeQ
#print axioms w1467Window
#print axioms gap_at_least_three_w1467
end Erdos287
