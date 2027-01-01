module
public import W1638
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1639P : Nat := 716975813
def w1639H : Nat := w1639P^401
def w1639N : Nat := 6*w1639H
def w1639Q : Nat := w1639N-1
def w1639U : Nat := 13590*(w1639Q/5000)
private theorem w1639BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1639BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1639BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1639BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1639BasePrime9281 : Nat.Prime 9281 := by norm_num
private theorem w1639BasePrime716975813 : Nat.Prime 716975813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(31,1),(89,1),(9281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1639BasePrime2 | exact w1639BasePrime7 | exact w1639BasePrime31 | exact w1639BasePrime89 | exact w1639BasePrime9281
  · decide +kernel
theorem w1639PrimeP : w1639P.Prime := w1639BasePrime716975813
theorem w1639PrimeQ : w1639Q.Prime :=
  companion_pair_pocklington w1639P 401 w1639Q w1639N 3 11800 w1639PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1639Window : intervalExcluded (w1639Q+1) w1639U :=
  prime_power_adjacent_window_both w1639Q 0 w1639P 400 w1639Q w1639U 2 16
    w1639PrimeQ w1639PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1639Complete : intervalExcluded 2 w1639U :=
  intervalExcluded_join _ _ _ _ w1638Complete w1639Window (by decide +kernel)
theorem gap_at_least_three_w1639 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1639U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1639Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1639PrimeQ
#print axioms w1639Window
#print axioms gap_at_least_three_w1639
end Erdos287
