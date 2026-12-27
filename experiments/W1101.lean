module
public import W1100
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1101P : Nat := 797314319
def w1101H : Nat := w1101P^388
def w1101N : Nat := 6*w1101H
def w1101Q : Nat := w1101N+1
def w1101U : Nat := 13590*(w1101N/5000)
private theorem w1101BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1101BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1101BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1101BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1101BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1101BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1101BasePrime6756901 : Nat.Prime 6756901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(5,2),(101,1),(223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1101BasePrime2 | exact w1101BasePrime3 | exact w1101BasePrime5 | exact w1101BasePrime101 | exact w1101BasePrime223
  · decide +kernel
private theorem w1101BasePrime797314319 : Nat.Prime 797314319 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(59,1),(6756901,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1101BasePrime2 | exact w1101BasePrime59 | exact w1101BasePrime6756901
  · decide +kernel
theorem w1101PrimeP : w1101P.Prime := w1101BasePrime797314319
theorem w1101PrimeQ : w1101Q.Prime :=
  prime_power_pocklington_fast w1101P 388 w1101Q 2 w1101PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1101Window : intervalExcluded (w1101N+1) w1101U :=
  prime_power_adjacent_window w1101P 387 w1101Q w1101N w1101U 16 2
    w1101PrimeP w1101PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1101Complete : intervalExcluded 2 w1101U :=
  intervalExcluded_join _ _ _ _ w1100Complete w1101Window (by decide +kernel)
theorem gap_at_least_three_w1101 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1101U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1101Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1101PrimeQ
#print axioms w1101Window
#print axioms gap_at_least_three_w1101
end Erdos287
