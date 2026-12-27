module
public import W1091
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1092P : Nat := 290865247
def w1092H : Nat := w1092P^408
def w1092N : Nat := 2*w1092H
def w1092Q : Nat := w1092N-1
def w1092U : Nat := 13590*(w1092Q/5000)
private theorem w1092BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1092BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1092BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1092BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1092BasePrime40031 : Nat.Prime 40031 := by norm_num
private theorem w1092BasePrime290865247 : Nat.Prime 290865247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(173,1),(40031,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1092BasePrime2 | exact w1092BasePrime3 | exact w1092BasePrime7 | exact w1092BasePrime173 | exact w1092BasePrime40031
  · decide +kernel
theorem w1092PrimeP : w1092P.Prime := w1092BasePrime290865247
theorem w1092PrimeQ : w1092Q.Prime :=
  companion_pair_pocklington w1092P 408 w1092Q w1092N 15 11474 w1092PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1092Window : intervalExcluded (w1092Q+1) w1092U :=
  prime_power_adjacent_window_both w1092Q 0 w1092P 407 w1092Q w1092U 2 5
    w1092PrimeQ w1092PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1092Complete : intervalExcluded 2 w1092U :=
  intervalExcluded_join _ _ _ _ w1091Complete w1092Window (by decide +kernel)
theorem gap_at_least_three_w1092 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1092U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1092Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1092PrimeQ
#print axioms w1092Window
#print axioms gap_at_least_three_w1092
end Erdos287
