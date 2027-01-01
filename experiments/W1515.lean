module
public import W1514
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1515P : Nat := 22908675356887
def w1515H : Nat := w1515P^264
def w1515N : Nat := 2*w1515H
def w1515Q : Nat := w1515N-1
def w1515U : Nat := 13590*(w1515Q/5000)
private theorem w1515BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1515BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1515BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1515BasePrime809 : Nat.Prime 809 := by norm_num
private theorem w1515BasePrime1031 : Nat.Prime 1031 := by norm_num
private theorem w1515BasePrime416149 : Nat.Prime 416149 := by norm_num
private theorem w1515BasePrime22908675356887 : Nat.Prime 22908675356887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(11,1),(809,1),(1031,1),(416149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1515BasePrime2 | exact w1515BasePrime3 | exact w1515BasePrime11 | exact w1515BasePrime809 | exact w1515BasePrime1031 | exact w1515BasePrime416149
  · decide +kernel
theorem w1515PrimeP : w1515P.Prime := w1515BasePrime22908675356887
theorem w1515PrimeQ : w1515Q.Prime :=
  companion_pair_pocklington w1515P 264 w1515Q w1515N 15 11719 w1515PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1515Window : intervalExcluded (w1515Q+1) w1515U :=
  prime_power_adjacent_window_both w1515Q 0 w1515P 263 w1515Q w1515U 2 5
    w1515PrimeQ w1515PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1515Complete : intervalExcluded 2 w1515U :=
  intervalExcluded_join _ _ _ _ w1514Complete w1515Window (by decide +kernel)
theorem gap_at_least_three_w1515 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1515U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1515Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1515PrimeQ
#print axioms w1515Window
#print axioms gap_at_least_three_w1515
end Erdos287
