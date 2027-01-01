module
public import W1692
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1693P : Nat := 82418741
def w1693H : Nat := w1693P^450
def w1693N : Nat := 2*w1693H
def w1693Q : Nat := w1693N-1
def w1693U : Nat := 13590*(w1693Q/5000)
private theorem w1693BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1693BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1693BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1693BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w1693BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1693BasePrime4120937 : Nat.Prime 4120937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(17,1),(157,1),(193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1693BasePrime2 | exact w1693BasePrime17 | exact w1693BasePrime157 | exact w1693BasePrime193
  · decide +kernel
private theorem w1693BasePrime82418741 : Nat.Prime 82418741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(4120937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1693BasePrime2 | exact w1693BasePrime5 | exact w1693BasePrime4120937
  · decide +kernel
theorem w1693PrimeP : w1693P.Prime := w1693BasePrime82418741
theorem w1693PrimeQ : w1693Q.Prime :=
  companion_pair_pocklington w1693P 450 w1693Q w1693N 15 11836 w1693PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1693Window : intervalExcluded (w1693Q+1) w1693U :=
  prime_power_adjacent_window_both w1693Q 0 w1693P 449 w1693Q w1693U 2 5
    w1693PrimeQ w1693PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1693Complete : intervalExcluded 2 w1693U :=
  intervalExcluded_join _ _ _ _ w1692Complete w1693Window (by decide +kernel)
theorem gap_at_least_three_w1693 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1693U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1693Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1693PrimeQ
#print axioms w1693Window
#print axioms gap_at_least_three_w1693
end Erdos287
