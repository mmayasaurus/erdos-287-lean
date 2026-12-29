module
public import W1272
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1273P : Nat := 76467239
def w1273H : Nat := w1273P^442
def w1273N : Nat := 6*w1273H
def w1273Q : Nat := w1273N+1
def w1273U : Nat := 13590*(w1273N/5000)
private theorem w1273BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1273BasePrime373 : Nat.Prime 373 := by norm_num
private theorem w1273BasePrime102503 : Nat.Prime 102503 := by norm_num
private theorem w1273BasePrime76467239 : Nat.Prime 76467239 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(373,1),(102503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1273BasePrime2 | exact w1273BasePrime373 | exact w1273BasePrime102503
  · decide +kernel
theorem w1273PrimeP : w1273P.Prime := w1273BasePrime76467239
theorem w1273PrimeQ : w1273Q.Prime :=
  prime_power_pocklington_fast w1273P 442 w1273Q 2 w1273PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1273Window : intervalExcluded (w1273N+1) w1273U :=
  prime_power_adjacent_window w1273P 441 w1273Q w1273N w1273U 16 2
    w1273PrimeP w1273PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1273Complete : intervalExcluded 2 w1273U :=
  intervalExcluded_join _ _ _ _ w1272Complete w1273Window (by decide +kernel)
theorem gap_at_least_three_w1273 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1273U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1273Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1273PrimeQ
#print axioms w1273Window
#print axioms gap_at_least_three_w1273
end Erdos287
