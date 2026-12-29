module
public import W1208
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1209P : Nat := 28545299
def w1209H : Nat := w1209P^466
def w1209N : Nat := 2*w1209H
def w1209Q : Nat := w1209N-1
def w1209U : Nat := 13590*(w1209Q/5000)
private theorem w1209BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1209BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1209BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1209BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1209BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1209BasePrime14272649 : Nat.Prime 14272649 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(19,1),(31,1),(233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1209BasePrime2 | exact w1209BasePrime13 | exact w1209BasePrime19 | exact w1209BasePrime31 | exact w1209BasePrime233
  · decide +kernel
private theorem w1209BasePrime28545299 : Nat.Prime 28545299 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(14272649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1209BasePrime2 | exact w1209BasePrime14272649
  · decide +kernel
theorem w1209PrimeP : w1209P.Prime := w1209BasePrime28545299
theorem w1209PrimeQ : w1209Q.Prime :=
  companion_pair_pocklington w1209P 466 w1209Q w1209N 9 11544 w1209PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1209Window : intervalExcluded (w1209Q+1) w1209U :=
  prime_power_adjacent_window_both w1209Q 0 w1209P 465 w1209Q w1209U 2 5
    w1209PrimeQ w1209PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1209Complete : intervalExcluded 2 w1209U :=
  intervalExcluded_join _ _ _ _ w1208Complete w1209Window (by decide +kernel)
theorem gap_at_least_three_w1209 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1209U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1209Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1209PrimeQ
#print axioms w1209Window
#print axioms gap_at_least_three_w1209
end Erdos287
