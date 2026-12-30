module
public import W1357
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1358P : Nat := 1719601292719
def w1358H : Nat := w1358P^286
def w1358N : Nat := 8*w1358H
def w1358Q : Nat := w1358N-1
def w1358U : Nat := 13590*(w1358Q/5000)
private theorem w1358BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1358BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1358BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1358BasePrime87433 : Nat.Prime 87433 := by norm_num
private theorem w1358BasePrime29531 : Nat.Prime 29531 := by norm_num
private theorem w1358BasePrime1719601292719 : Nat.Prime 1719601292719 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(37,1),(87433,1),(29531,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1358BasePrime2 | exact w1358BasePrime3 | exact w1358BasePrime37 | exact w1358BasePrime87433 | exact w1358BasePrime29531
  · decide +kernel
theorem w1358PrimeP : w1358P.Prime := w1358BasePrime1719601292719
theorem w1358PrimeQ : w1358Q.Prime :=
  companion_pair_pocklington w1358P 286 w1358Q w1358N 3 11629 w1358PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1358Window : intervalExcluded (w1358Q+1) w1358U :=
  prime_power_adjacent_window_both w1358Q 0 w1358P 285 w1358Q w1358U 2 21
    w1358PrimeQ w1358PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1358Complete : intervalExcluded 2 w1358U :=
  intervalExcluded_join _ _ _ _ w1357Complete w1358Window (by decide +kernel)
theorem gap_at_least_three_w1358 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1358U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1358Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1358PrimeQ
#print axioms w1358Window
#print axioms gap_at_least_three_w1358
end Erdos287
