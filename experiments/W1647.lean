module
public import W1646
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1647P : Nat := 85371231887
def w1647H : Nat := w1647P^325
def w1647N : Nat := 6*w1647H
def w1647Q : Nat := w1647N-1
def w1647U : Nat := 13590*(w1647Q/5000)
private theorem w1647BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1647BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1647BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1647BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1647BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1647BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1647BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1647BasePrime10050769 : Nat.Prime 10050769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,4),(3,2),(7,1),(13,2),(59,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1647BasePrime2 | exact w1647BasePrime3 | exact w1647BasePrime7 | exact w1647BasePrime13 | exact w1647BasePrime59
  · decide +kernel
private theorem w1647BasePrime85371231887 : Nat.Prime 85371231887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(31,1),(137,1),(10050769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1647BasePrime2 | exact w1647BasePrime31 | exact w1647BasePrime137 | exact w1647BasePrime10050769
  · decide +kernel
theorem w1647PrimeP : w1647P.Prime := w1647BasePrime85371231887
theorem w1647PrimeQ : w1647Q.Prime :=
  companion_pair_pocklington w1647P 325 w1647Q w1647N 4 11806 w1647PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1647Window : intervalExcluded (w1647Q+1) w1647U :=
  prime_power_adjacent_window_both w1647Q 0 w1647P 324 w1647Q w1647U 2 16
    w1647PrimeQ w1647PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1647Complete : intervalExcluded 2 w1647U :=
  intervalExcluded_join _ _ _ _ w1646Complete w1647Window (by decide +kernel)
theorem gap_at_least_three_w1647 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1647U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1647Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1647PrimeQ
#print axioms w1647Window
#print axioms gap_at_least_three_w1647
end Erdos287
