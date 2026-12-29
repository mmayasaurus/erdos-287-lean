module
public import W1313
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1314P : Nat := 8547584227681
def w1314H : Nat := w1314P^270
def w1314N : Nat := 2*w1314H
def w1314Q : Nat := w1314N-1
def w1314U : Nat := 13590*(w1314Q/5000)
private theorem w1314BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1314BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1314BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1314BasePrime617 : Nat.Prime 617 := by norm_num
private theorem w1314BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1314BasePrime232753 : Nat.Prime 232753 := by norm_num
private theorem w1314BasePrime28861373 : Nat.Prime 28861373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(31,1),(232753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1314BasePrime2 | exact w1314BasePrime31 | exact w1314BasePrime232753
  · decide +kernel
private theorem w1314BasePrime8547584227681 : Nat.Prime 8547584227681 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,5),(3,1),(5,1),(617,1),(28861373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1314BasePrime2 | exact w1314BasePrime3 | exact w1314BasePrime5 | exact w1314BasePrime617 | exact w1314BasePrime28861373
  · decide +kernel
theorem w1314PrimeP : w1314P.Prime := w1314BasePrime8547584227681
theorem w1314PrimeQ : w1314Q.Prime :=
  companion_pair_pocklington w1314P 270 w1314Q w1314N 15 11601 w1314PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1314Window : intervalExcluded (w1314Q+1) w1314U :=
  prime_power_adjacent_window_both w1314Q 0 w1314P 269 w1314Q w1314U 2 5
    w1314PrimeQ w1314PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1314Complete : intervalExcluded 2 w1314U :=
  intervalExcluded_join _ _ _ _ w1313Complete w1314Window (by decide +kernel)
theorem gap_at_least_three_w1314 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1314U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1314Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1314PrimeQ
#print axioms w1314Window
#print axioms gap_at_least_three_w1314
end Erdos287
