module
public import W828
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w829P : Nat := 28820807
def w829H : Nat := w829P^456
def w829N : Nat := 2*w829H
def w829Q : Nat := w829N-1
def w829U : Nat := 13590*(w829Q/5000)
private theorem w829BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w829BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w829BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w829BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w829BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w829BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w829BasePrime2058629 : Nat.Prime 2058629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(13,1),(59,1),(61,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w829BasePrime2 | exact w829BasePrime11 | exact w829BasePrime13 | exact w829BasePrime59 | exact w829BasePrime61
  · decide +kernel
private theorem w829BasePrime28820807 : Nat.Prime 28820807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(2058629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w829BasePrime2 | exact w829BasePrime7 | exact w829BasePrime2058629
  · decide +kernel
theorem w829PrimeP : w829P.Prime := w829BasePrime28820807
theorem w829PrimeQ : w829Q.Prime :=
  companion_pair_pocklington w829P 456 w829Q w829N 9 11302 w829PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w829Window : intervalExcluded (w829Q+1) w829U :=
  prime_power_adjacent_window_both w829Q 0 w829P 455 w829Q w829U 2 5
    w829PrimeQ w829PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w829Complete : intervalExcluded 2 w829U :=
  intervalExcluded_join _ _ _ _ w828Complete w829Window (by decide +kernel)
theorem gap_at_least_three_w829 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w829U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w829Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w829PrimeQ
#print axioms w829Window
#print axioms gap_at_least_three_w829
end Erdos287
