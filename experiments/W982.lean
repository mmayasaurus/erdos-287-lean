module
public import W981
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w982P : Nat := 2086759
def w982H : Nat := w982P^543
def w982N : Nat := 2*w982H
def w982Q : Nat := w982N-1
def w982U : Nat := 13590*(w982Q/5000)
private theorem w982BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w982BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w982BasePrime115931 : Nat.Prime 115931 := by norm_num
private theorem w982BasePrime2086759 : Nat.Prime 2086759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(115931,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w982BasePrime2 | exact w982BasePrime3 | exact w982BasePrime115931
  · decide +kernel
theorem w982PrimeP : w982P.Prime := w982BasePrime2086759
theorem w982PrimeQ : w982Q.Prime :=
  companion_pair_pocklington w982P 543 w982Q w982N 3 11402 w982PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w982Window : intervalExcluded (w982Q+1) w982U :=
  prime_power_adjacent_window_both w982Q 0 w982P 542 w982Q w982U 2 5
    w982PrimeQ w982PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w982Complete : intervalExcluded 2 w982U :=
  intervalExcluded_join _ _ _ _ w981Complete w982Window (by decide +kernel)
theorem gap_at_least_three_w982 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w982U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w982Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w982PrimeQ
#print axioms w982Window
#print axioms gap_at_least_three_w982
end Erdos287
