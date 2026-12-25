module
public import W589
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w590P : Nat := 17754557
def w590H : Nat := w590P^463
def w590N : Nat := 2*w590H
def w590Q : Nat := w590N+1
def w590U : Nat := 13590*(w590N/5000)
private theorem w590BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w590BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w590BasePrime9133 : Nat.Prime 9133 := by norm_num
private theorem w590BasePrime4438639 : Nat.Prime 4438639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,5),(9133,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w590BasePrime2 | exact w590BasePrime3 | exact w590BasePrime9133
  · decide +kernel
private theorem w590BasePrime17754557 : Nat.Prime 17754557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4438639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w590BasePrime2 | exact w590BasePrime4438639
  · decide +kernel
theorem w590PrimeP : w590P.Prime := w590BasePrime17754557
theorem w590PrimeQ : w590Q.Prime :=
  prime_power_pocklington_fast w590P 463 w590Q 2 w590PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w590Window : intervalExcluded (w590N+1) w590U :=
  prime_power_adjacent_window w590P 462 w590Q w590N w590U 5 2
    w590PrimeP w590PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w590Complete : intervalExcluded 2 w590U :=
  intervalExcluded_join _ _ _ _ w589Complete w590Window (by decide +kernel)
theorem gap_at_least_three_w590 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w590U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w590Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w590PrimeQ
#print axioms w590Window
#print axioms gap_at_least_three_w590
end Erdos287
