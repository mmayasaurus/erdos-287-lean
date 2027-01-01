module
public import W1607
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1608P : Nat := 36293693
def w1608H : Nat := w1608P^469
def w1608N : Nat := 6*w1608H
def w1608Q : Nat := w1608N+1
def w1608U : Nat := 13590*(w1608N/5000)
private theorem w1608BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1608BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1608BasePrime221303 : Nat.Prime 221303 := by norm_num
private theorem w1608BasePrime36293693 : Nat.Prime 36293693 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(41,1),(221303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1608BasePrime2 | exact w1608BasePrime41 | exact w1608BasePrime221303
  · decide +kernel
theorem w1608PrimeP : w1608P.Prime := w1608BasePrime36293693
theorem w1608PrimeQ : w1608Q.Prime :=
  prime_power_pocklington_fast w1608P 469 w1608Q 2 w1608PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1608Window : intervalExcluded (w1608N+1) w1608U :=
  prime_power_adjacent_window w1608P 468 w1608Q w1608N w1608U 16 2
    w1608PrimeP w1608PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1608Complete : intervalExcluded 2 w1608U :=
  intervalExcluded_join _ _ _ _ w1607Complete w1608Window (by decide +kernel)
theorem gap_at_least_three_w1608 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1608U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1608Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1608PrimeQ
#print axioms w1608Window
#print axioms gap_at_least_three_w1608
end Erdos287
