module
public import W1471
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1472P : Nat := 16859683
def w1472H : Nat := w1472P^487
def w1472N : Nat := 2*w1472H
def w1472Q : Nat := w1472N-1
def w1472U : Nat := 13590*(w1472Q/5000)
private theorem w1472BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1472BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1472BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1472BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1472BasePrime463 : Nat.Prime 463 := by norm_num
private theorem w1472BasePrime16859683 : Nat.Prime 16859683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(17,2),(463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1472BasePrime2 | exact w1472BasePrime3 | exact w1472BasePrime7 | exact w1472BasePrime17 | exact w1472BasePrime463
  · decide +kernel
theorem w1472PrimeP : w1472P.Prime := w1472BasePrime16859683
theorem w1472PrimeQ : w1472Q.Prime :=
  companion_pair_pocklington w1472P 487 w1472Q w1472N 3 11694 w1472PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1472Window : intervalExcluded (w1472Q+1) w1472U :=
  prime_power_adjacent_window_both w1472Q 0 w1472P 486 w1472Q w1472U 2 5
    w1472PrimeQ w1472PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1472Complete : intervalExcluded 2 w1472U :=
  intervalExcluded_join _ _ _ _ w1471Complete w1472Window (by decide +kernel)
theorem gap_at_least_three_w1472 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1472U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1472Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1472PrimeQ
#print axioms w1472Window
#print axioms gap_at_least_three_w1472
end Erdos287
