module
public import W1663
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1664P : Nat := 419672132023
def w1664H : Nat := w1664P^306
def w1664N : Nat := 4*w1664H
def w1664Q : Nat := w1664N+1
def w1664U : Nat := 13590*(w1664N/5000)
private theorem w1664BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1664BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1664BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1664BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1664BasePrime701 : Nat.Prime 701 := by norm_num
private theorem w1664BasePrime116293 : Nat.Prime 116293 := by norm_num
private theorem w1664BasePrime489128359 : Nat.Prime 489128359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(701,1),(116293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1664BasePrime2 | exact w1664BasePrime3 | exact w1664BasePrime701 | exact w1664BasePrime116293
  · decide +kernel
private theorem w1664BasePrime419672132023 : Nat.Prime 419672132023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(13,1),(489128359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1664BasePrime2 | exact w1664BasePrime3 | exact w1664BasePrime11 | exact w1664BasePrime13 | exact w1664BasePrime489128359
  · decide +kernel
theorem w1664PrimeP : w1664P.Prime := w1664BasePrime419672132023
theorem w1664PrimeQ : w1664Q.Prime :=
  prime_power_pocklington_fast w1664P 306 w1664Q 2 w1664PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1664Window : intervalExcluded (w1664N+1) w1664U :=
  prime_power_adjacent_window w1664P 305 w1664Q w1664N w1664U 10 2
    w1664PrimeP w1664PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1664Complete : intervalExcluded 2 w1664U :=
  intervalExcluded_join _ _ _ _ w1663Complete w1664Window (by decide +kernel)
theorem gap_at_least_three_w1664 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1664U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1664Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1664PrimeQ
#print axioms w1664Window
#print axioms gap_at_least_three_w1664
end Erdos287
