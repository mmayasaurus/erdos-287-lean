module
public import W927
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w928P : Nat := 151366826357
def w928H : Nat := w928P^306
def w928N : Nat := 4*w928H
def w928Q : Nat := w928N+1
def w928U : Nat := 13590*(w928N/5000)
private theorem w928BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w928BasePrime61583 : Nat.Prime 61583 := by norm_num
private theorem w928BasePrime614483 : Nat.Prime 614483 := by norm_num
private theorem w928BasePrime151366826357 : Nat.Prime 151366826357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(61583,1),(614483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w928BasePrime2 | exact w928BasePrime61583 | exact w928BasePrime614483
  · decide +kernel
theorem w928PrimeP : w928P.Prime := w928BasePrime151366826357
theorem w928PrimeQ : w928Q.Prime :=
  prime_power_pocklington_fast w928P 306 w928Q 2 w928PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w928Window : intervalExcluded (w928N+1) w928U :=
  prime_power_adjacent_window w928P 305 w928Q w928N w928U 10 2
    w928PrimeP w928PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w928Complete : intervalExcluded 2 w928U :=
  intervalExcluded_join _ _ _ _ w927Complete w928Window (by decide +kernel)
theorem gap_at_least_three_w928 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w928U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w928Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w928PrimeQ
#print axioms w928Window
#print axioms gap_at_least_three_w928
end Erdos287
