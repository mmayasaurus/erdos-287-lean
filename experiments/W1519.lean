module
public import W1518
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1519P : Nat := 2031965087
def w1519H : Nat := w1519P^379
def w1519N : Nat := 6*w1519H
def w1519Q : Nat := w1519N-1
def w1519U : Nat := 13590*(w1519Q/5000)
private theorem w1519BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1519BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1519BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1519BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1519BasePrime757 : Nat.Prime 757 := by norm_num
private theorem w1519BasePrime1389853 : Nat.Prime 1389853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(17,1),(757,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1519BasePrime2 | exact w1519BasePrime3 | exact w1519BasePrime17 | exact w1519BasePrime757
  · decide +kernel
private theorem w1519BasePrime2031965087 : Nat.Prime 2031965087 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(43,1),(1389853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1519BasePrime2 | exact w1519BasePrime17 | exact w1519BasePrime43 | exact w1519BasePrime1389853
  · decide +kernel
theorem w1519PrimeP : w1519P.Prime := w1519BasePrime2031965087
theorem w1519PrimeQ : w1519Q.Prime :=
  companion_pair_pocklington w1519P 379 w1519Q w1519N 3 11723 w1519PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1519Window : intervalExcluded (w1519Q+1) w1519U :=
  prime_power_adjacent_window_both w1519Q 0 w1519P 378 w1519Q w1519U 2 16
    w1519PrimeQ w1519PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1519Complete : intervalExcluded 2 w1519U :=
  intervalExcluded_join _ _ _ _ w1518Complete w1519Window (by decide +kernel)
theorem gap_at_least_three_w1519 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1519U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1519Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1519PrimeQ
#print axioms w1519Window
#print axioms gap_at_least_three_w1519
end Erdos287
