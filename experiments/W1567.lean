module
public import W1566
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1567P : Nat := 1724826017
def w1567H : Nat := w1567P^383
def w1567N : Nat := 6*w1567H
def w1567Q : Nat := w1567N+1
def w1567U : Nat := 13590*(w1567N/5000)
private theorem w1567BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1567BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1567BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1567BasePrime6661 : Nat.Prime 6661 := by norm_num
private theorem w1567BasePrime53900813 : Nat.Prime 53900813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,1),(17,2),(6661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1567BasePrime2 | exact w1567BasePrime7 | exact w1567BasePrime17 | exact w1567BasePrime6661
  · decide +kernel
private theorem w1567BasePrime1724826017 : Nat.Prime 1724826017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(53900813,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1567BasePrime2 | exact w1567BasePrime53900813
  · decide +kernel
theorem w1567PrimeP : w1567P.Prime := w1567BasePrime1724826017
theorem w1567PrimeQ : w1567Q.Prime :=
  prime_power_pocklington_fast w1567P 383 w1567Q 2 w1567PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1567Window : intervalExcluded (w1567N+1) w1567U :=
  prime_power_adjacent_window w1567P 382 w1567Q w1567N w1567U 16 2
    w1567PrimeP w1567PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1567Complete : intervalExcluded 2 w1567U :=
  intervalExcluded_join _ _ _ _ w1566Complete w1567Window (by decide +kernel)
theorem gap_at_least_three_w1567 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1567U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1567Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1567PrimeQ
#print axioms w1567Window
#print axioms gap_at_least_three_w1567
end Erdos287
