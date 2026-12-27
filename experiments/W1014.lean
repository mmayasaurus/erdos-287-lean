module
public import W1013
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1014P : Nat := 24680503
def w1014H : Nat := w1014P^465
def w1014N : Nat := 6*w1014H
def w1014Q : Nat := w1014N-1
def w1014U : Nat := 13590*(w1014Q/5000)
private theorem w1014BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1014BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1014BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1014BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1014BasePrime17807 : Nat.Prime 17807 := by norm_num
private theorem w1014BasePrime24680503 : Nat.Prime 24680503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(7,1),(11,1),(17807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1014BasePrime2 | exact w1014BasePrime3 | exact w1014BasePrime7 | exact w1014BasePrime11 | exact w1014BasePrime17807
  · decide +kernel
theorem w1014PrimeP : w1014P.Prime := w1014BasePrime24680503
theorem w1014PrimeQ : w1014Q.Prime :=
  companion_pair_pocklington w1014P 465 w1014Q w1014N 3 11423 w1014PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1014Window : intervalExcluded (w1014Q+1) w1014U :=
  prime_power_adjacent_window_both w1014Q 0 w1014P 464 w1014Q w1014U 2 16
    w1014PrimeQ w1014PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1014Complete : intervalExcluded 2 w1014U :=
  intervalExcluded_join _ _ _ _ w1013Complete w1014Window (by decide +kernel)
theorem gap_at_least_three_w1014 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1014U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1014Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1014PrimeQ
#print axioms w1014Window
#print axioms gap_at_least_three_w1014
end Erdos287
