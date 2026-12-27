module
public import W1109
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1110P : Nat := 5131759
def w1110H : Nat := w1110P^515
def w1110N : Nat := 2*w1110H
def w1110Q : Nat := w1110N-1
def w1110U : Nat := 13590*(w1110Q/5000)
private theorem w1110BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1110BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1110BasePrime855293 : Nat.Prime 855293 := by norm_num
private theorem w1110BasePrime5131759 : Nat.Prime 5131759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(855293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1110BasePrime2 | exact w1110BasePrime3 | exact w1110BasePrime855293
  · decide +kernel
theorem w1110PrimeP : w1110P.Prime := w1110BasePrime5131759
theorem w1110PrimeQ : w1110Q.Prime :=
  companion_pair_pocklington w1110P 515 w1110Q w1110N 3 11482 w1110PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1110Window : intervalExcluded (w1110Q+1) w1110U :=
  prime_power_adjacent_window_both w1110Q 0 w1110P 514 w1110Q w1110U 2 5
    w1110PrimeQ w1110PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1110Complete : intervalExcluded 2 w1110U :=
  intervalExcluded_join _ _ _ _ w1109Complete w1110Window (by decide +kernel)
theorem gap_at_least_three_w1110 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1110U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1110Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1110PrimeQ
#print axioms w1110Window
#print axioms gap_at_least_three_w1110
end Erdos287
