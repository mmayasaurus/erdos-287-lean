module
public import W737
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w738P : Nat := 97422674653
def w738H : Nat := w738P^308
def w738N : Nat := 2*w738H
def w738Q : Nat := w738N-1
def w738U : Nat := 13590*(w738Q/5000)
private theorem w738BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w738BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w738BasePrime86573 : Nat.Prime 86573 := by norm_num
private theorem w738BasePrime31259 : Nat.Prime 31259 := by norm_num
private theorem w738BasePrime97422674653 : Nat.Prime 97422674653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(86573,1),(31259,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w738BasePrime2 | exact w738BasePrime3 | exact w738BasePrime86573 | exact w738BasePrime31259
  · decide +kernel
theorem w738PrimeP : w738P.Prime := w738BasePrime97422674653
theorem w738PrimeQ : w738Q.Prime :=
  companion_pair_pocklington w738P 308 w738Q w738N 5 11246 w738PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w738Window : intervalExcluded (w738Q+1) w738U :=
  prime_power_adjacent_window_both w738Q 0 w738P 307 w738Q w738U 2 5
    w738PrimeQ w738PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w738Complete : intervalExcluded 2 w738U :=
  intervalExcluded_join _ _ _ _ w737Complete w738Window (by decide +kernel)
theorem gap_at_least_three_w738 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w738U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w738Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w738PrimeQ
#print axioms w738Window
#print axioms gap_at_least_three_w738
end Erdos287
