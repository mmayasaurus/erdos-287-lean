module
public import W1662
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1663P : Nat := 7097914193
def w1663H : Nat := w1663P^361
def w1663N : Nat := 6*w1663H
def w1663Q : Nat := w1663N+1
def w1663U : Nat := 13590*(w1663N/5000)
private theorem w1663BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1663BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1663BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1663BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1663BasePrime421 : Nat.Prime 421 := by norm_num
private theorem w1663BasePrime2977313 : Nat.Prime 2977313 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(13,1),(17,1),(421,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1663BasePrime2 | exact w1663BasePrime13 | exact w1663BasePrime17 | exact w1663BasePrime421
  · decide +kernel
private theorem w1663BasePrime7097914193 : Nat.Prime 7097914193 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(149,1),(2977313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1663BasePrime2 | exact w1663BasePrime149 | exact w1663BasePrime2977313
  · decide +kernel
theorem w1663PrimeP : w1663P.Prime := w1663BasePrime7097914193
theorem w1663PrimeQ : w1663Q.Prime :=
  prime_power_pocklington_fast w1663P 361 w1663Q 2 w1663PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1663Window : intervalExcluded (w1663N+1) w1663U :=
  prime_power_adjacent_window w1663P 360 w1663Q w1663N w1663U 16 2
    w1663PrimeP w1663PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1663Complete : intervalExcluded 2 w1663U :=
  intervalExcluded_join _ _ _ _ w1662Complete w1663Window (by decide +kernel)
theorem gap_at_least_three_w1663 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1663U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1663Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1663PrimeQ
#print axioms w1663Window
#print axioms gap_at_least_three_w1663
end Erdos287
