module
public import W1363
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1364P : Nat := 226413337
def w1364H : Nat := w1364P^419
def w1364N : Nat := 6*w1364H
def w1364Q : Nat := w1364N-1
def w1364U : Nat := 13590*(w1364Q/5000)
private theorem w1364BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1364BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1364BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1364BasePrime347 : Nat.Prime 347 := by norm_num
private theorem w1364BasePrime877 : Nat.Prime 877 := by norm_num
private theorem w1364BasePrime226413337 : Nat.Prime 226413337 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(31,1),(347,1),(877,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1364BasePrime2 | exact w1364BasePrime3 | exact w1364BasePrime31 | exact w1364BasePrime347 | exact w1364BasePrime877
  · decide +kernel
theorem w1364PrimeP : w1364P.Prime := w1364BasePrime226413337
theorem w1364PrimeQ : w1364Q.Prime :=
  companion_pair_pocklington w1364P 419 w1364Q w1364N 3 11633 w1364PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1364Window : intervalExcluded (w1364Q+1) w1364U :=
  prime_power_adjacent_window_both w1364Q 0 w1364P 418 w1364Q w1364U 2 16
    w1364PrimeQ w1364PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1364Complete : intervalExcluded 2 w1364U :=
  intervalExcluded_join _ _ _ _ w1363Complete w1364Window (by decide +kernel)
theorem gap_at_least_three_w1364 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1364U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1364Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1364PrimeQ
#print axioms w1364Window
#print axioms gap_at_least_three_w1364
end Erdos287
