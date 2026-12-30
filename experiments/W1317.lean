module
public import W1316
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1317P : Nat := 55225217
def w1317H : Nat := w1317P^451
def w1317N : Nat := 6*w1317H
def w1317Q : Nat := w1317N-1
def w1317U : Nat := 13590*(w1317Q/5000)
private theorem w1317BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1317BasePrime431447 : Nat.Prime 431447 := by norm_num
private theorem w1317BasePrime55225217 : Nat.Prime 55225217 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(431447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1317BasePrime2 | exact w1317BasePrime431447
  · decide +kernel
theorem w1317PrimeP : w1317P.Prime := w1317BasePrime55225217
theorem w1317PrimeQ : w1317Q.Prime :=
  companion_pair_pocklington w1317P 451 w1317Q w1317N 3 11603 w1317PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1317Window : intervalExcluded (w1317Q+1) w1317U :=
  prime_power_adjacent_window_both w1317Q 0 w1317P 450 w1317Q w1317U 2 16
    w1317PrimeQ w1317PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1317Complete : intervalExcluded 2 w1317U :=
  intervalExcluded_join _ _ _ _ w1316Complete w1317Window (by decide +kernel)
theorem gap_at_least_three_w1317 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1317U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1317Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1317PrimeQ
#print axioms w1317Window
#print axioms gap_at_least_three_w1317
end Erdos287
