module
public import W1757
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1758P : Nat := 58948003
def w1758H : Nat := w1758P^460
def w1758N : Nat := 2*w1758H
def w1758Q : Nat := w1758N-1
def w1758U : Nat := 13590*(w1758Q/5000)
private theorem w1758BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1758BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1758BasePrime547 : Nat.Prime 547 := by norm_num
private theorem w1758BasePrime5987 : Nat.Prime 5987 := by norm_num
private theorem w1758BasePrime58948003 : Nat.Prime 58948003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(547,1),(5987,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1758BasePrime2 | exact w1758BasePrime3 | exact w1758BasePrime547 | exact w1758BasePrime5987
  · decide +kernel
theorem w1758PrimeP : w1758P.Prime := w1758BasePrime58948003
theorem w1758PrimeQ : w1758Q.Prime :=
  companion_pair_pocklington w1758P 460 w1758Q w1758N 5 11876 w1758PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1758Window : intervalExcluded (w1758Q+1) w1758U :=
  prime_power_adjacent_window_both w1758Q 0 w1758P 459 w1758Q w1758U 2 5
    w1758PrimeQ w1758PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1758Complete : intervalExcluded 2 w1758U :=
  intervalExcluded_join _ _ _ _ w1757Complete w1758Window (by decide +kernel)
theorem gap_at_least_three_w1758 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1758U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1758Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1758PrimeQ
#print axioms w1758Window
#print axioms gap_at_least_three_w1758
end Erdos287
