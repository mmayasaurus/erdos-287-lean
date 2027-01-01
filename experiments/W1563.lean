module
public import W1562
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1563P : Nat := 1728184067089
def w1563H : Nat := w1563P^289
def w1563N : Nat := 10*w1563H
def w1563Q : Nat := w1563N+1
def w1563U : Nat := 13590*(w1563N/5000)
private theorem w1563BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1563BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1563BasePrime66373 : Nat.Prime 66373 := by norm_num
private theorem w1563BasePrime542447 : Nat.Prime 542447 := by norm_num
private theorem w1563BasePrime1728184067089 : Nat.Prime 1728184067089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,4),(3,1),(66373,1),(542447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1563BasePrime2 | exact w1563BasePrime3 | exact w1563BasePrime66373 | exact w1563BasePrime542447
  · decide +kernel
theorem w1563PrimeP : w1563P.Prime := w1563BasePrime1728184067089
theorem w1563PrimeQ : w1563Q.Prime :=
  prime_power_pocklington_fast w1563P 289 w1563Q 2 w1563PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1563Window : intervalExcluded (w1563N+1) w1563U :=
  prime_power_adjacent_window w1563P 288 w1563Q w1563N w1563U 27 2
    w1563PrimeP w1563PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1563Complete : intervalExcluded 2 w1563U :=
  intervalExcluded_join _ _ _ _ w1562Complete w1563Window (by decide +kernel)
theorem gap_at_least_three_w1563 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1563U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1563Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1563PrimeQ
#print axioms w1563Window
#print axioms gap_at_least_three_w1563
end Erdos287
