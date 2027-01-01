module
public import W1745
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1746P : Nat := 12159297473437
def w1746H : Nat := w1746P^273
def w1746N : Nat := 6*w1746H
def w1746Q : Nat := w1746N-1
def w1746U : Nat := 13590*(w1746Q/5000)
private theorem w1746BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1746BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1746BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1746BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1746BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1746BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1746BasePrime2819 : Nat.Prime 2819 := by norm_num
private theorem w1746BasePrime16102129 : Nat.Prime 16102129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=22) (factorization:=[(2,4),(3,1),(7,1),(17,1),(2819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1746BasePrime2 | exact w1746BasePrime3 | exact w1746BasePrime7 | exact w1746BasePrime17 | exact w1746BasePrime2819
  · decide +kernel
private theorem w1746BasePrime64408517 : Nat.Prime 64408517 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(16102129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1746BasePrime2 | exact w1746BasePrime16102129
  · decide +kernel
private theorem w1746BasePrime112586087717 : Nat.Prime 112586087717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19,1),(23,1),(64408517,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1746BasePrime2 | exact w1746BasePrime19 | exact w1746BasePrime23 | exact w1746BasePrime64408517
  · decide +kernel
private theorem w1746BasePrime12159297473437 : Nat.Prime 12159297473437 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(112586087717,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1746BasePrime2 | exact w1746BasePrime3 | exact w1746BasePrime112586087717
  · decide +kernel
theorem w1746PrimeP : w1746P.Prime := w1746BasePrime12159297473437
theorem w1746PrimeQ : w1746Q.Prime :=
  companion_pair_pocklington w1746P 273 w1746Q w1746N 4 11871 w1746PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1746Window : intervalExcluded (w1746Q+1) w1746U :=
  prime_power_adjacent_window_both w1746Q 0 w1746P 272 w1746Q w1746U 2 16
    w1746PrimeQ w1746PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1746Complete : intervalExcluded 2 w1746U :=
  intervalExcluded_join _ _ _ _ w1745Complete w1746Window (by decide +kernel)
theorem gap_at_least_three_w1746 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1746U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1746Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1746PrimeQ
#print axioms w1746Window
#print axioms gap_at_least_three_w1746
end Erdos287
