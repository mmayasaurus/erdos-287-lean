module
public import W1379
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1380P : Nat := 28873217501
def w1380H : Nat := w1380P^335
def w1380N : Nat := 6*w1380H
def w1380Q : Nat := w1380N+1
def w1380U : Nat := 13590*(w1380N/5000)
private theorem w1380BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1380BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1380BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1380BasePrime112129 : Nat.Prime 112129 := by norm_num
private theorem w1380BasePrime28873217501 : Nat.Prime 28873217501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,4),(103,1),(112129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1380BasePrime2 | exact w1380BasePrime5 | exact w1380BasePrime103 | exact w1380BasePrime112129
  · decide +kernel
theorem w1380PrimeP : w1380P.Prime := w1380BasePrime28873217501
theorem w1380PrimeQ : w1380Q.Prime :=
  prime_power_pocklington_fast w1380P 335 w1380Q 2 w1380PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1380Window : intervalExcluded (w1380N+1) w1380U :=
  prime_power_adjacent_window w1380P 334 w1380Q w1380N w1380U 16 2
    w1380PrimeP w1380PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1380Complete : intervalExcluded 2 w1380U :=
  intervalExcluded_join _ _ _ _ w1379Complete w1380Window (by decide +kernel)
theorem gap_at_least_three_w1380 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1380U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1380Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1380PrimeQ
#print axioms w1380Window
#print axioms gap_at_least_three_w1380
end Erdos287
