module
public import W611
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w612P : Nat := 1322869
def w612H : Nat := w612P^549
def w612N : Nat := 2*w612H
def w612Q : Nat := w612N-1
def w612U : Nat := 13590*(w612Q/5000)
private theorem w612BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w612BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w612BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w612BasePrime4793 : Nat.Prime 4793 := by norm_num
private theorem w612BasePrime1322869 : Nat.Prime 1322869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(23,1),(4793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w612BasePrime2 | exact w612BasePrime3 | exact w612BasePrime23 | exact w612BasePrime4793
  · decide +kernel
theorem w612PrimeP : w612P.Prime := w612BasePrime1322869
theorem w612PrimeQ : w612Q.Prime :=
  companion_pair_pocklington w612P 549 w612Q w612N 3 11167 w612PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w612Window : intervalExcluded (w612Q+1) w612U :=
  prime_power_adjacent_window_both w612Q 0 w612P 548 w612Q w612U 2 5
    w612PrimeQ w612PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w612Complete : intervalExcluded 2 w612U :=
  intervalExcluded_join _ _ _ _ w611Complete w612Window (by decide +kernel)
theorem gap_at_least_three_w612 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w612U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w612Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w612PrimeQ
#print axioms w612Window
#print axioms gap_at_least_three_w612
end Erdos287
