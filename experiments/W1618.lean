module
public import W1617
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1618P : Nat := 182728579933
def w1618H : Nat := w1618P^315
def w1618N : Nat := 2*w1618H
def w1618Q : Nat := w1618N-1
def w1618U : Nat := 13590*(w1618Q/5000)
private theorem w1618BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1618BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1618BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1618BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1618BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1618BasePrime6997 : Nat.Prime 6997 := by norm_num
private theorem w1618BasePrime2350993 : Nat.Prime 2350993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(7,1),(6997,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1618BasePrime2 | exact w1618BasePrime3 | exact w1618BasePrime7 | exact w1618BasePrime6997
  · decide +kernel
private theorem w1618BasePrime182728579933 : Nat.Prime 182728579933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(17,1),(127,1),(2350993,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1618BasePrime2 | exact w1618BasePrime3 | exact w1618BasePrime17 | exact w1618BasePrime127 | exact w1618BasePrime2350993
  · decide +kernel
theorem w1618PrimeP : w1618P.Prime := w1618BasePrime182728579933
theorem w1618PrimeQ : w1618Q.Prime :=
  companion_pair_pocklington w1618P 315 w1618Q w1618N 3 11787 w1618PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1618Window : intervalExcluded (w1618Q+1) w1618U :=
  prime_power_adjacent_window_both w1618Q 0 w1618P 314 w1618Q w1618U 2 5
    w1618PrimeQ w1618PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1618Complete : intervalExcluded 2 w1618U :=
  intervalExcluded_join _ _ _ _ w1617Complete w1618Window (by decide +kernel)
theorem gap_at_least_three_w1618 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1618U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1618Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1618PrimeQ
#print axioms w1618Window
#print axioms gap_at_least_three_w1618
end Erdos287
