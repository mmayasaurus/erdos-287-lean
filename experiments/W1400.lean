module
public import W1399
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1400P : Nat := 39372497
def w1400H : Nat := w1400P^462
def w1400N : Nat := 4*w1400H
def w1400Q : Nat := w1400N+1
def w1400U : Nat := 13590*(w1400N/5000)
private theorem w1400BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1400BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1400BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1400BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1400BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1400BasePrime2460781 : Nat.Prime 2460781 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,2),(3,4),(5,1),(7,2),(31,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1400BasePrime2 | exact w1400BasePrime3 | exact w1400BasePrime5 | exact w1400BasePrime7 | exact w1400BasePrime31
  · decide +kernel
private theorem w1400BasePrime39372497 : Nat.Prime 39372497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(2460781,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1400BasePrime2 | exact w1400BasePrime2460781
  · decide +kernel
theorem w1400PrimeP : w1400P.Prime := w1400BasePrime39372497
theorem w1400PrimeQ : w1400Q.Prime :=
  prime_power_pocklington_fast w1400P 462 w1400Q 2 w1400PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1400Window : intervalExcluded (w1400N+1) w1400U :=
  prime_power_adjacent_window w1400P 461 w1400Q w1400N w1400U 10 2
    w1400PrimeP w1400PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1400Complete : intervalExcluded 2 w1400U :=
  intervalExcluded_join _ _ _ _ w1399Complete w1400Window (by decide +kernel)
theorem gap_at_least_three_w1400 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1400U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1400Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1400PrimeQ
#print axioms w1400Window
#print axioms gap_at_least_three_w1400
end Erdos287
