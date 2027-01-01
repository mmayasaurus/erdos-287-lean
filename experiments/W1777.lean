module
public import W1776
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1777P : Nat := 31269489347
def w1777H : Nat := w1777P^341
def w1777N : Nat := 8*w1777H
def w1777Q : Nat := w1777N+1
def w1777U : Nat := 13590*(w1777N/5000)
private theorem w1777BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1777BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1777BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1777BasePrime618463 : Nat.Prime 618463 := by norm_num
private theorem w1777BasePrime488585771 : Nat.Prime 488585771 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(79,1),(618463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1777BasePrime2 | exact w1777BasePrime5 | exact w1777BasePrime79 | exact w1777BasePrime618463
  · decide +kernel
private theorem w1777BasePrime15634744673 : Nat.Prime 15634744673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(488585771,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1777BasePrime2 | exact w1777BasePrime488585771
  · decide +kernel
private theorem w1777BasePrime31269489347 : Nat.Prime 31269489347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(15634744673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1777BasePrime2 | exact w1777BasePrime15634744673
  · decide +kernel
theorem w1777PrimeP : w1777P.Prime := w1777BasePrime31269489347
theorem w1777PrimeQ : w1777Q.Prime :=
  prime_power_pocklington_fast w1777P 341 w1777Q 2 w1777PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1777Window : intervalExcluded (w1777N+1) w1777U :=
  prime_power_adjacent_window w1777P 340 w1777Q w1777N w1777U 21 2
    w1777PrimeP w1777PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1777Complete : intervalExcluded 2 w1777U :=
  intervalExcluded_join _ _ _ _ w1776Complete w1777Window (by decide +kernel)
theorem gap_at_least_three_w1777 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1777U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1777Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1777PrimeQ
#print axioms w1777Window
#print axioms gap_at_least_three_w1777
end Erdos287
