module
public import W1329
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1330P : Nat := 3048823
def w1330H : Nat := w1330P^539
def w1330N : Nat := 2*w1330H
def w1330Q : Nat := w1330N-1
def w1330U : Nat := 13590*(w1330Q/5000)
private theorem w1330BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1330BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1330BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1330BasePrime24197 : Nat.Prime 24197 := by norm_num
private theorem w1330BasePrime3048823 : Nat.Prime 3048823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(7,1),(24197,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1330BasePrime2 | exact w1330BasePrime3 | exact w1330BasePrime7 | exact w1330BasePrime24197
  · decide +kernel
theorem w1330PrimeP : w1330P.Prime := w1330BasePrime3048823
theorem w1330PrimeQ : w1330Q.Prime :=
  companion_pair_pocklington w1330P 539 w1330Q w1330N 3 11612 w1330PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1330Window : intervalExcluded (w1330Q+1) w1330U :=
  prime_power_adjacent_window_both w1330Q 0 w1330P 538 w1330Q w1330U 2 5
    w1330PrimeQ w1330PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1330Complete : intervalExcluded 2 w1330U :=
  intervalExcluded_join _ _ _ _ w1329Complete w1330Window (by decide +kernel)
theorem gap_at_least_three_w1330 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1330U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1330Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1330PrimeQ
#print axioms w1330Window
#print axioms gap_at_least_three_w1330
end Erdos287
