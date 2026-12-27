module
public import W1057
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1058P : Nat := 2337397
def w1058H : Nat := w1058P^541
def w1058N : Nat := 2*w1058H
def w1058Q : Nat := w1058N-1
def w1058U : Nat := 13590*(w1058Q/5000)
private theorem w1058BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1058BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1058BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1058BasePrime1787 : Nat.Prime 1787 := by norm_num
private theorem w1058BasePrime2337397 : Nat.Prime 2337397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(109,1),(1787,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1058BasePrime2 | exact w1058BasePrime3 | exact w1058BasePrime109 | exact w1058BasePrime1787
  · decide +kernel
theorem w1058PrimeP : w1058P.Prime := w1058BasePrime2337397
theorem w1058PrimeQ : w1058Q.Prime :=
  companion_pair_pocklington w1058P 541 w1058Q w1058N 3 11448 w1058PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1058Window : intervalExcluded (w1058Q+1) w1058U :=
  prime_power_adjacent_window_both w1058Q 0 w1058P 540 w1058Q w1058U 2 5
    w1058PrimeQ w1058PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1058Complete : intervalExcluded 2 w1058U :=
  intervalExcluded_join _ _ _ _ w1057Complete w1058Window (by decide +kernel)
theorem gap_at_least_three_w1058 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1058U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1058Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1058PrimeQ
#print axioms w1058Window
#print axioms gap_at_least_three_w1058
end Erdos287
