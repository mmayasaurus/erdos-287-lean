module
public import W1150
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1151P : Nat := 184988729
def w1151H : Nat := w1151P^419
def w1151N : Nat := 6*w1151H
def w1151Q : Nat := w1151N-1
def w1151U : Nat := 13590*(w1151Q/5000)
private theorem w1151BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1151BasePrime569 : Nat.Prime 569 := by norm_num
private theorem w1151BasePrime40639 : Nat.Prime 40639 := by norm_num
private theorem w1151BasePrime184988729 : Nat.Prime 184988729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(569,1),(40639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1151BasePrime2 | exact w1151BasePrime569 | exact w1151BasePrime40639
  · decide +kernel
theorem w1151PrimeP : w1151P.Prime := w1151BasePrime184988729
theorem w1151PrimeQ : w1151Q.Prime :=
  companion_pair_pocklington w1151P 419 w1151Q w1151N 3 11511 w1151PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1151Window : intervalExcluded (w1151Q+1) w1151U :=
  prime_power_adjacent_window_both w1151Q 0 w1151P 418 w1151Q w1151U 2 16
    w1151PrimeQ w1151PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1151Complete : intervalExcluded 2 w1151U :=
  intervalExcluded_join _ _ _ _ w1150Complete w1151Window (by decide +kernel)
theorem gap_at_least_three_w1151 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1151U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1151Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1151PrimeQ
#print axioms w1151Window
#print axioms gap_at_least_three_w1151
end Erdos287
