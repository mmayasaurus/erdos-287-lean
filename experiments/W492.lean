module
public import W491
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w492P : Nat := 11462989
def w492H : Nat := w492P^473
def w492N : Nat := 2*w492H
def w492Q : Nat := w492N-1
def w492U : Nat := 13590*(w492Q/5000)
private theorem w492BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w492BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w492BasePrime421 : Nat.Prime 421 := by norm_num
private theorem w492BasePrime2269 : Nat.Prime 2269 := by norm_num
private theorem w492BasePrime11462989 : Nat.Prime 11462989 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(421,1),(2269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w492BasePrime2 | exact w492BasePrime3 | exact w492BasePrime421 | exact w492BasePrime2269
  · decide +kernel
theorem w492PrimeP : w492P.Prime := w492BasePrime11462989
theorem w492PrimeQ : w492Q.Prime :=
  companion_pair_pocklington w492P 473 w492Q w492N 3 11095 w492PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w492Window : intervalExcluded (w492Q+1) w492U :=
  prime_power_adjacent_window_both w492Q 0 w492P 472 w492Q w492U 2 5
    w492PrimeQ w492PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w492Complete : intervalExcluded 2 w492U :=
  intervalExcluded_join _ _ _ _ w491Complete w492Window (by decide +kernel)
theorem gap_at_least_three_w492 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w492U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w492Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w492PrimeQ
#print axioms w492Window
#print axioms gap_at_least_three_w492
end Erdos287
