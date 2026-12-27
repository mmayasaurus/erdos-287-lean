module
public import W1046
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1047P : Nat := 1620603059557
def w1047H : Nat := w1047P^282
def w1047N : Nat := 4*w1047H
def w1047Q : Nat := w1047N+1
def w1047U : Nat := 13590*(w1047N/5000)
private theorem w1047BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1047BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1047BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1047BasePrime19379 : Nat.Prime 19379 := by norm_num
private theorem w1047BasePrime536069 : Nat.Prime 536069 := by norm_num
private theorem w1047BasePrime1620603059557 : Nat.Prime 1620603059557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(13,1),(19379,1),(536069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1047BasePrime2 | exact w1047BasePrime3 | exact w1047BasePrime13 | exact w1047BasePrime19379 | exact w1047BasePrime536069
  · decide +kernel
theorem w1047PrimeP : w1047P.Prime := w1047BasePrime1620603059557
theorem w1047PrimeQ : w1047Q.Prime :=
  prime_power_pocklington_fast w1047P 282 w1047Q 2 w1047PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1047Window : intervalExcluded (w1047N+1) w1047U :=
  prime_power_adjacent_window w1047P 281 w1047Q w1047N w1047U 10 2
    w1047PrimeP w1047PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1047Complete : intervalExcluded 2 w1047U :=
  intervalExcluded_join _ _ _ _ w1046Complete w1047Window (by decide +kernel)
theorem gap_at_least_three_w1047 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1047U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1047Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1047PrimeQ
#print axioms w1047Window
#print axioms gap_at_least_three_w1047
end Erdos287
