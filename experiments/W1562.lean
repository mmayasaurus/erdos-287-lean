module
public import W1561
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1562P : Nat := 140307676383067
def w1562H : Nat := w1562P^250
def w1562N : Nat := 6*w1562H
def w1562Q : Nat := w1562N-1
def w1562U : Nat := 13590*(w1562Q/5000)
private theorem w1562BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1562BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1562BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1562BasePrime2129 : Nat.Prime 2129 := by norm_num
private theorem w1562BasePrime2969 : Nat.Prime 2969 := by norm_num
private theorem w1562BasePrime78713 : Nat.Prime 78713 := by norm_num
private theorem w1562BasePrime140307676383067 : Nat.Prime 140307676383067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(47,1),(2129,1),(2969,1),(78713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1562BasePrime2 | exact w1562BasePrime3 | exact w1562BasePrime47 | exact w1562BasePrime2129 | exact w1562BasePrime2969 | exact w1562BasePrime78713
  · decide +kernel
theorem w1562PrimeP : w1562P.Prime := w1562BasePrime140307676383067
theorem w1562PrimeQ : w1562Q.Prime :=
  companion_pair_pocklington w1562P 250 w1562Q w1562N 3 11753 w1562PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1562Window : intervalExcluded (w1562Q+1) w1562U :=
  prime_power_adjacent_window_both w1562Q 0 w1562P 249 w1562Q w1562U 2 16
    w1562PrimeQ w1562PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1562Complete : intervalExcluded 2 w1562U :=
  intervalExcluded_join _ _ _ _ w1561Complete w1562Window (by decide +kernel)
theorem gap_at_least_three_w1562 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1562U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1562Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1562PrimeQ
#print axioms w1562Window
#print axioms gap_at_least_three_w1562
end Erdos287
