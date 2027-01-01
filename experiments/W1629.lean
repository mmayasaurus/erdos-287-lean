module
public import W1628
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1629P : Nat := 12567119
def w1629H : Nat := w1629P^500
def w1629N : Nat := 6*w1629H
def w1629Q : Nat := w1629N+1
def w1629U : Nat := 13590*(w1629N/5000)
private theorem w1629BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1629BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1629BasePrime106501 : Nat.Prime 106501 := by norm_num
private theorem w1629BasePrime12567119 : Nat.Prime 12567119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(59,1),(106501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1629BasePrime2 | exact w1629BasePrime59 | exact w1629BasePrime106501
  · decide +kernel
theorem w1629PrimeP : w1629P.Prime := w1629BasePrime12567119
theorem w1629PrimeQ : w1629Q.Prime :=
  prime_power_pocklington_fast w1629P 500 w1629Q 2 w1629PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1629Window : intervalExcluded (w1629N+1) w1629U :=
  prime_power_adjacent_window w1629P 499 w1629Q w1629N w1629U 16 2
    w1629PrimeP w1629PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1629Complete : intervalExcluded 2 w1629U :=
  intervalExcluded_join _ _ _ _ w1628Complete w1629Window (by decide +kernel)
theorem gap_at_least_three_w1629 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1629U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1629Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1629PrimeQ
#print axioms w1629Window
#print axioms gap_at_least_three_w1629
end Erdos287
