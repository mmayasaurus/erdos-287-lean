module
public import W1563
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1564P : Nat := 277346893
def w1564H : Nat := w1564P^419
def w1564N : Nat := 2*w1564H
def w1564Q : Nat := w1564N-1
def w1564U : Nat := 13590*(w1564Q/5000)
private theorem w1564BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1564BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1564BasePrime433 : Nat.Prime 433 := by norm_num
private theorem w1564BasePrime53377 : Nat.Prime 53377 := by norm_num
private theorem w1564BasePrime277346893 : Nat.Prime 277346893 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(433,1),(53377,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1564BasePrime2 | exact w1564BasePrime3 | exact w1564BasePrime433 | exact w1564BasePrime53377
  · decide +kernel
theorem w1564PrimeP : w1564P.Prime := w1564BasePrime277346893
theorem w1564PrimeQ : w1564Q.Prime :=
  companion_pair_pocklington w1564P 419 w1564Q w1564N 3 11754 w1564PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1564Window : intervalExcluded (w1564Q+1) w1564U :=
  prime_power_adjacent_window_both w1564Q 0 w1564P 418 w1564Q w1564U 2 5
    w1564PrimeQ w1564PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1564Complete : intervalExcluded 2 w1564U :=
  intervalExcluded_join _ _ _ _ w1563Complete w1564Window (by decide +kernel)
theorem gap_at_least_three_w1564 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1564U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1564Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1564PrimeQ
#print axioms w1564Window
#print axioms gap_at_least_three_w1564
end Erdos287
