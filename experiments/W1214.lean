module
public import W1213
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1214P : Nat := 2319170621
def w1214H : Nat := w1214P^371
def w1214N : Nat := 8*w1214H
def w1214Q : Nat := w1214N+1
def w1214U : Nat := 13590*(w1214N/5000)
private theorem w1214BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1214BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1214BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1214BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1214BasePrime120539 : Nat.Prime 120539 := by norm_num
private theorem w1214BasePrime8919887 : Nat.Prime 8919887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(37,1),(120539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1214BasePrime2 | exact w1214BasePrime37 | exact w1214BasePrime120539
  · decide +kernel
private theorem w1214BasePrime2319170621 : Nat.Prime 2319170621 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(13,1),(8919887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1214BasePrime2 | exact w1214BasePrime5 | exact w1214BasePrime13 | exact w1214BasePrime8919887
  · decide +kernel
theorem w1214PrimeP : w1214P.Prime := w1214BasePrime2319170621
theorem w1214PrimeQ : w1214Q.Prime :=
  prime_power_pocklington_fast w1214P 371 w1214Q 2 w1214PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1214Window : intervalExcluded (w1214N+1) w1214U :=
  prime_power_adjacent_window w1214P 370 w1214Q w1214N w1214U 21 2
    w1214PrimeP w1214PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1214Complete : intervalExcluded 2 w1214U :=
  intervalExcluded_join _ _ _ _ w1213Complete w1214Window (by decide +kernel)
theorem gap_at_least_three_w1214 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1214U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1214Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1214PrimeQ
#print axioms w1214Window
#print axioms gap_at_least_three_w1214
end Erdos287
