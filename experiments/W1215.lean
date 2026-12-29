module
public import W1214
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1215P : Nat := 329615191
def w1215H : Nat := w1215P^408
def w1215N : Nat := 2*w1215H
def w1215Q : Nat := w1215N-1
def w1215U : Nat := 13590*(w1215Q/5000)
private theorem w1215BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1215BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1215BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1215BasePrime33911 : Nat.Prime 33911 := by norm_num
private theorem w1215BasePrime1220797 : Nat.Prime 1220797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(33911,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1215BasePrime2 | exact w1215BasePrime3 | exact w1215BasePrime33911
  · decide +kernel
private theorem w1215BasePrime329615191 : Nat.Prime 329615191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,3),(5,1),(1220797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1215BasePrime2 | exact w1215BasePrime3 | exact w1215BasePrime5 | exact w1215BasePrime1220797
  · decide +kernel
theorem w1215PrimeP : w1215P.Prime := w1215BasePrime329615191
theorem w1215PrimeQ : w1215Q.Prime :=
  companion_pair_pocklington w1215P 408 w1215Q w1215N 9 11547 w1215PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1215Window : intervalExcluded (w1215Q+1) w1215U :=
  prime_power_adjacent_window_both w1215Q 0 w1215P 407 w1215Q w1215U 2 5
    w1215PrimeQ w1215PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1215Complete : intervalExcluded 2 w1215U :=
  intervalExcluded_join _ _ _ _ w1214Complete w1215Window (by decide +kernel)
theorem gap_at_least_three_w1215 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1215U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1215Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1215PrimeQ
#print axioms w1215Window
#print axioms gap_at_least_three_w1215
end Erdos287
