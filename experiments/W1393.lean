module
public import W1392
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1393P : Nat := 6698434609
def w1393H : Nat := w1393P^357
def w1393N : Nat := 2*w1393H
def w1393Q : Nat := w1393N-1
def w1393U : Nat := 13590*(w1393Q/5000)
private theorem w1393BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1393BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1393BasePrime2797 : Nat.Prime 2797 := by norm_num
private theorem w1393BasePrime16631 : Nat.Prime 16631 := by norm_num
private theorem w1393BasePrime6698434609 : Nat.Prime 6698434609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,2),(2797,1),(16631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1393BasePrime2 | exact w1393BasePrime3 | exact w1393BasePrime2797 | exact w1393BasePrime16631
  · decide +kernel
theorem w1393PrimeP : w1393P.Prime := w1393BasePrime6698434609
theorem w1393PrimeQ : w1393Q.Prime :=
  companion_pair_pocklington w1393P 357 w1393Q w1393N 3 11655 w1393PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1393Window : intervalExcluded (w1393Q+1) w1393U :=
  prime_power_adjacent_window_both w1393Q 0 w1393P 356 w1393Q w1393U 2 5
    w1393PrimeQ w1393PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1393Complete : intervalExcluded 2 w1393U :=
  intervalExcluded_join _ _ _ _ w1392Complete w1393Window (by decide +kernel)
theorem gap_at_least_three_w1393 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1393U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1393Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1393PrimeQ
#print axioms w1393Window
#print axioms gap_at_least_three_w1393
end Erdos287
