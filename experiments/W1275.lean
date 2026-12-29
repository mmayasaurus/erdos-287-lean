module
public import W1274
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1275P : Nat := 14207068521319
def w1275H : Nat := w1275P^265
def w1275N : Nat := 2*w1275H
def w1275Q : Nat := w1275N-1
def w1275U : Nat := 13590*(w1275Q/5000)
private theorem w1275BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1275BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1275BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w1275BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1275BasePrime7993 : Nat.Prime 7993 := by norm_num
private theorem w1275BasePrime58453 : Nat.Prime 58453 := by norm_num
private theorem w1275BasePrime13082015213 : Nat.Prime 13082015213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(7993,1),(58453,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1275BasePrime2 | exact w1275BasePrime7 | exact w1275BasePrime7993 | exact w1275BasePrime58453
  · decide +kernel
private theorem w1275BasePrime14207068521319 : Nat.Prime 14207068521319 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(181,1),(13082015213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1275BasePrime2 | exact w1275BasePrime3 | exact w1275BasePrime181 | exact w1275BasePrime13082015213
  · decide +kernel
theorem w1275PrimeP : w1275P.Prime := w1275BasePrime14207068521319
theorem w1275PrimeQ : w1275Q.Prime :=
  companion_pair_pocklington w1275P 265 w1275Q w1275N 3 11581 w1275PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1275Window : intervalExcluded (w1275Q+1) w1275U :=
  prime_power_adjacent_window_both w1275Q 0 w1275P 264 w1275Q w1275U 2 5
    w1275PrimeQ w1275PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1275Complete : intervalExcluded 2 w1275U :=
  intervalExcluded_join _ _ _ _ w1274Complete w1275Window (by decide +kernel)
theorem gap_at_least_three_w1275 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1275U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1275Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1275PrimeQ
#print axioms w1275Window
#print axioms gap_at_least_three_w1275
end Erdos287
