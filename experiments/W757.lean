module
public import W756
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w757P : Nat := 3456533
def w757H : Nat := w757P^518
def w757N : Nat := 6*w757H
def w757Q : Nat := w757N-1
def w757U : Nat := 13590*(w757Q/5000)
private theorem w757BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w757BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w757BasePrime37571 : Nat.Prime 37571 := by norm_num
private theorem w757BasePrime3456533 : Nat.Prime 3456533 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23,1),(37571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w757BasePrime2 | exact w757BasePrime23 | exact w757BasePrime37571
  · decide +kernel
theorem w757PrimeP : w757P.Prime := w757BasePrime3456533
theorem w757PrimeQ : w757Q.Prime :=
  companion_pair_pocklington w757P 518 w757Q w757N 3 11256 w757PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w757Window : intervalExcluded (w757Q+1) w757U :=
  prime_power_adjacent_window_both w757Q 0 w757P 517 w757Q w757U 2 16
    w757PrimeQ w757PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w757Complete : intervalExcluded 2 w757U :=
  intervalExcluded_join _ _ _ _ w756Complete w757Window (by decide +kernel)
theorem gap_at_least_three_w757 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w757U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w757Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w757PrimeQ
#print axioms w757Window
#print axioms gap_at_least_three_w757
end Erdos287
