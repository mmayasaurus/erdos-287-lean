module
public import W452
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w453P : Nat := 4352251
def w453H : Nat := w453P^502
def w453N : Nat := 2*w453H
def w453Q : Nat := w453N-1
def w453U : Nat := 13590*(w453Q/5000)
private theorem w453BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w453BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w453BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w453BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w453BasePrime829 : Nat.Prime 829 := by norm_num
private theorem w453BasePrime4352251 : Nat.Prime 4352251 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(5,3),(7,1),(829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w453BasePrime2 | exact w453BasePrime3 | exact w453BasePrime5 | exact w453BasePrime7 | exact w453BasePrime829
  · decide +kernel
theorem w453PrimeP : w453P.Prime := w453BasePrime4352251
theorem w453PrimeQ : w453Q.Prime :=
  companion_pair_pocklington w453P 502 w453Q w453N 9 11073 w453PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w453Window : intervalExcluded (w453Q+1) w453U :=
  prime_power_adjacent_window_both w453Q 0 w453P 501 w453Q w453U 2 5
    w453PrimeQ w453PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w453Complete : intervalExcluded 2 w453U :=
  intervalExcluded_join _ _ _ _ w452Complete w453Window (by decide +kernel)
theorem gap_at_least_three_w453 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w453U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w453Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w453PrimeQ
#print axioms w453Window
#print axioms gap_at_least_three_w453
end Erdos287
