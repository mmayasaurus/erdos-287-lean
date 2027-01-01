module
public import W1548
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1549P : Nat := 38321377
def w1549H : Nat := w1549P^466
def w1549N : Nat := 6*w1549H
def w1549Q : Nat := w1549N-1
def w1549U : Nat := 13590*(w1549Q/5000)
private theorem w1549BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1549BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1549BasePrime399181 : Nat.Prime 399181 := by norm_num
private theorem w1549BasePrime38321377 : Nat.Prime 38321377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(399181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1549BasePrime2 | exact w1549BasePrime3 | exact w1549BasePrime399181
  · decide +kernel
theorem w1549PrimeP : w1549P.Prime := w1549BasePrime38321377
theorem w1549PrimeQ : w1549Q.Prime :=
  companion_pair_pocklington w1549P 466 w1549Q w1549N 3 11743 w1549PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1549Window : intervalExcluded (w1549Q+1) w1549U :=
  prime_power_adjacent_window_both w1549Q 0 w1549P 465 w1549Q w1549U 2 16
    w1549PrimeQ w1549PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1549Complete : intervalExcluded 2 w1549U :=
  intervalExcluded_join _ _ _ _ w1548Complete w1549Window (by decide +kernel)
theorem gap_at_least_three_w1549 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1549U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1549Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1549PrimeQ
#print axioms w1549Window
#print axioms gap_at_least_three_w1549
end Erdos287
