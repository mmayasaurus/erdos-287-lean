module
public import W1620
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1621P : Nat := 280652987
def w1621H : Nat := w1621P^420
def w1621N : Nat := 2*w1621H
def w1621Q : Nat := w1621N-1
def w1621U : Nat := 13590*(w1621Q/5000)
private theorem w1621BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1621BasePrime739 : Nat.Prime 739 := by norm_num
private theorem w1621BasePrime189887 : Nat.Prime 189887 := by norm_num
private theorem w1621BasePrime280652987 : Nat.Prime 280652987 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(739,1),(189887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1621BasePrime2 | exact w1621BasePrime739 | exact w1621BasePrime189887
  · decide +kernel
theorem w1621PrimeP : w1621P.Prime := w1621BasePrime280652987
theorem w1621PrimeQ : w1621Q.Prime :=
  companion_pair_pocklington w1621P 420 w1621Q w1621N 17 11789 w1621PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1621Window : intervalExcluded (w1621Q+1) w1621U :=
  prime_power_adjacent_window_both w1621Q 0 w1621P 419 w1621Q w1621U 2 5
    w1621PrimeQ w1621PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1621Complete : intervalExcluded 2 w1621U :=
  intervalExcluded_join _ _ _ _ w1620Complete w1621Window (by decide +kernel)
theorem gap_at_least_three_w1621 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1621U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1621Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1621PrimeQ
#print axioms w1621Window
#print axioms gap_at_least_three_w1621
end Erdos287
