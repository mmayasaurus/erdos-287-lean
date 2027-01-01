module
public import W1461
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1462P : Nat := 2767823
def w1462H : Nat := w1462P^546
def w1462N : Nat := 6*w1462H
def w1462Q : Nat := w1462N-1
def w1462U : Nat := 13590*(w1462Q/5000)
private theorem w1462BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1462BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1462BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1462BasePrime331 : Nat.Prime 331 := by norm_num
private theorem w1462BasePrime2767823 : Nat.Prime 2767823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(37,1),(113,1),(331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1462BasePrime2 | exact w1462BasePrime37 | exact w1462BasePrime113 | exact w1462BasePrime331
  · decide +kernel
theorem w1462PrimeP : w1462P.Prime := w1462BasePrime2767823
theorem w1462PrimeQ : w1462Q.Prime :=
  companion_pair_pocklington w1462P 546 w1462Q w1462N 3 11689 w1462PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1462Window : intervalExcluded (w1462Q+1) w1462U :=
  prime_power_adjacent_window_both w1462Q 0 w1462P 545 w1462Q w1462U 2 16
    w1462PrimeQ w1462PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1462Complete : intervalExcluded 2 w1462U :=
  intervalExcluded_join _ _ _ _ w1461Complete w1462Window (by decide +kernel)
theorem gap_at_least_three_w1462 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1462U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1462Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1462PrimeQ
#print axioms w1462Window
#print axioms gap_at_least_three_w1462
end Erdos287
