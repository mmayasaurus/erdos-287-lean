module
public import W1426
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1427P : Nat := 24836090689
def w1427H : Nat := w1427P^338
def w1427N : Nat := 2*w1427H
def w1427Q : Nat := w1427N-1
def w1427U : Nat := 13590*(w1427Q/5000)
private theorem w1427BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1427BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1427BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1427BasePrime426913 : Nat.Prime 426913 := by norm_num
private theorem w1427BasePrime24836090689 : Nat.Prime 24836090689 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,6),(3,2),(101,1),(426913,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1427BasePrime2 | exact w1427BasePrime3 | exact w1427BasePrime101 | exact w1427BasePrime426913
  · decide +kernel
theorem w1427PrimeP : w1427P.Prime := w1427BasePrime24836090689
theorem w1427PrimeQ : w1427Q.Prime :=
  companion_pair_pocklington w1427P 338 w1427Q w1427N 5 11674 w1427PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1427Window : intervalExcluded (w1427Q+1) w1427U :=
  prime_power_adjacent_window_both w1427Q 0 w1427P 337 w1427Q w1427U 2 5
    w1427PrimeQ w1427PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1427Complete : intervalExcluded 2 w1427U :=
  intervalExcluded_join _ _ _ _ w1426Complete w1427Window (by decide +kernel)
theorem gap_at_least_three_w1427 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1427U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1427Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1427PrimeQ
#print axioms w1427Window
#print axioms gap_at_least_three_w1427
end Erdos287
