module
public import W1215
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1216P : Nat := 84976086431
def w1216H : Nat := w1216P^318
def w1216N : Nat := 2*w1216H
def w1216Q : Nat := w1216N-1
def w1216U : Nat := 13590*(w1216Q/5000)
private theorem w1216BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1216BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1216BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1216BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1216BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1216BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1216BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w1216BasePrime157363123 : Nat.Prime 157363123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(71,1),(113,1),(467,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1216BasePrime2 | exact w1216BasePrime3 | exact w1216BasePrime7 | exact w1216BasePrime71 | exact w1216BasePrime113 | exact w1216BasePrime467
  · decide +kernel
private theorem w1216BasePrime8497608643 : Nat.Prime 8497608643 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(157363123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1216BasePrime2 | exact w1216BasePrime3 | exact w1216BasePrime157363123
  · decide +kernel
private theorem w1216BasePrime84976086431 : Nat.Prime 84976086431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(8497608643,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1216BasePrime2 | exact w1216BasePrime5 | exact w1216BasePrime8497608643
  · decide +kernel
theorem w1216PrimeP : w1216P.Prime := w1216BasePrime84976086431
theorem w1216PrimeQ : w1216Q.Prime :=
  companion_pair_pocklington w1216P 318 w1216Q w1216N 9 11548 w1216PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1216Window : intervalExcluded (w1216Q+1) w1216U :=
  prime_power_adjacent_window_both w1216Q 0 w1216P 317 w1216Q w1216U 2 5
    w1216PrimeQ w1216PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1216Complete : intervalExcluded 2 w1216U :=
  intervalExcluded_join _ _ _ _ w1215Complete w1216Window (by decide +kernel)
theorem gap_at_least_three_w1216 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1216U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1216Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1216PrimeQ
#print axioms w1216Window
#print axioms gap_at_least_three_w1216
end Erdos287
