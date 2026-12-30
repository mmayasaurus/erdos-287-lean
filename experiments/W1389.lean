module
public import W1388
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1389P : Nat := 6070759
def w1389H : Nat := w1389P^517
def w1389N : Nat := 4*w1389H
def w1389Q : Nat := w1389N+1
def w1389U : Nat := 13590*(w1389N/5000)
private theorem w1389BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1389BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1389BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1389BasePrime43991 : Nat.Prime 43991 := by norm_num
private theorem w1389BasePrime6070759 : Nat.Prime 6070759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(43991,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1389BasePrime2 | exact w1389BasePrime3 | exact w1389BasePrime23 | exact w1389BasePrime43991
  · decide +kernel
theorem w1389PrimeP : w1389P.Prime := w1389BasePrime6070759
theorem w1389PrimeQ : w1389Q.Prime :=
  prime_power_pocklington_fast w1389P 517 w1389Q 2 w1389PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1389Window : intervalExcluded (w1389N+1) w1389U :=
  prime_power_adjacent_window w1389P 516 w1389Q w1389N w1389U 10 2
    w1389PrimeP w1389PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1389Complete : intervalExcluded 2 w1389U :=
  intervalExcluded_join _ _ _ _ w1388Complete w1389Window (by decide +kernel)
theorem gap_at_least_three_w1389 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1389U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1389Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1389PrimeQ
#print axioms w1389Window
#print axioms gap_at_least_three_w1389
end Erdos287
