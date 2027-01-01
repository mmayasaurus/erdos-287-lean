module
public import W1773
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1774P : Nat := 79104101
def w1774H : Nat := w1774P^453
def w1774N : Nat := 6*w1774H
def w1774Q : Nat := w1774N+1
def w1774U : Nat := 13590*(w1774N/5000)
private theorem w1774BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1774BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1774BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1774BasePrime5309 : Nat.Prime 5309 := by norm_num
private theorem w1774BasePrime79104101 : Nat.Prime 79104101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,2),(149,1),(5309,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1774BasePrime2 | exact w1774BasePrime5 | exact w1774BasePrime149 | exact w1774BasePrime5309
  · decide +kernel
theorem w1774PrimeP : w1774P.Prime := w1774BasePrime79104101
theorem w1774PrimeQ : w1774Q.Prime :=
  prime_power_pocklington_fast w1774P 453 w1774Q 2 w1774PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1774Window : intervalExcluded (w1774N+1) w1774U :=
  prime_power_adjacent_window w1774P 452 w1774Q w1774N w1774U 16 2
    w1774PrimeP w1774PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1774Complete : intervalExcluded 2 w1774U :=
  intervalExcluded_join _ _ _ _ w1773Complete w1774Window (by decide +kernel)
theorem gap_at_least_three_w1774 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1774U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1774Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1774PrimeQ
#print axioms w1774Window
#print axioms gap_at_least_three_w1774
end Erdos287
