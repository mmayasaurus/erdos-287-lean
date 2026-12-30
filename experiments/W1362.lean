module
public import W1361
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1362P : Nat := 4521001
def w1362H : Nat := w1362P^526
def w1362N : Nat := 2*w1362H
def w1362Q : Nat := w1362N-1
def w1362U : Nat := 13590*(w1362Q/5000)
private theorem w1362BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1362BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1362BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1362BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1362BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1362BasePrime4521001 : Nat.Prime 4521001 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=38) (factorization:=[(2,3),(3,1),(5,3),(11,1),(137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1362BasePrime2 | exact w1362BasePrime3 | exact w1362BasePrime5 | exact w1362BasePrime11 | exact w1362BasePrime137
  · decide +kernel
theorem w1362PrimeP : w1362P.Prime := w1362BasePrime4521001
theorem w1362PrimeQ : w1362Q.Prime :=
  companion_pair_pocklington w1362P 526 w1362Q w1362N 5 11631 w1362PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1362Window : intervalExcluded (w1362Q+1) w1362U :=
  prime_power_adjacent_window_both w1362Q 0 w1362P 525 w1362Q w1362U 2 5
    w1362PrimeQ w1362PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1362Complete : intervalExcluded 2 w1362U :=
  intervalExcluded_join _ _ _ _ w1361Complete w1362Window (by decide +kernel)
theorem gap_at_least_three_w1362 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1362U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1362Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1362PrimeQ
#print axioms w1362Window
#print axioms gap_at_least_three_w1362
end Erdos287
