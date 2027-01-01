module
public import W1491
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1492P : Nat := 4061377
def w1492H : Nat := w1492P^533
def w1492N : Nat := 2*w1492H
def w1492Q : Nat := w1492N-1
def w1492U : Nat := 13590*(w1492Q/5000)
private theorem w1492BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1492BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1492BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1492BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w1492BasePrime4061377 : Nat.Prime 4061377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,6),(3,2),(11,1),(641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1492BasePrime2 | exact w1492BasePrime3 | exact w1492BasePrime11 | exact w1492BasePrime641
  · decide +kernel
theorem w1492PrimeP : w1492P.Prime := w1492BasePrime4061377
theorem w1492PrimeQ : w1492Q.Prime :=
  companion_pair_pocklington w1492P 533 w1492Q w1492N 3 11704 w1492PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1492Window : intervalExcluded (w1492Q+1) w1492U :=
  prime_power_adjacent_window_both w1492Q 0 w1492P 532 w1492Q w1492U 2 5
    w1492PrimeQ w1492PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1492Complete : intervalExcluded 2 w1492U :=
  intervalExcluded_join _ _ _ _ w1491Complete w1492Window (by decide +kernel)
theorem gap_at_least_three_w1492 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1492U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1492Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1492PrimeQ
#print axioms w1492Window
#print axioms gap_at_least_three_w1492
end Erdos287
