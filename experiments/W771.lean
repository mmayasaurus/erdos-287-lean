module
public import W770
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w771P : Nat := 781243116869
def w771H : Nat := w771P^285
def w771N : Nat := 2*w771H
def w771Q : Nat := w771N+1
def w771U : Nat := 13590*(w771N/5000)
private theorem w771BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w771BasePrime11093 : Nat.Prime 11093 := by norm_num
private theorem w771BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w771BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w771BasePrime2521 : Nat.Prime 2521 := by norm_num
private theorem w771BasePrime4401667 : Nat.Prime 4401667 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(97,1),(2521,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w771BasePrime2 | exact w771BasePrime3 | exact w771BasePrime97 | exact w771BasePrime2521
  · decide +kernel
private theorem w771BasePrime17606669 : Nat.Prime 17606669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4401667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w771BasePrime2 | exact w771BasePrime4401667
  · decide +kernel
private theorem w771BasePrime781243116869 : Nat.Prime 781243116869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11093,1),(17606669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w771BasePrime2 | exact w771BasePrime11093 | exact w771BasePrime17606669
  · decide +kernel
theorem w771PrimeP : w771P.Prime := w771BasePrime781243116869
theorem w771PrimeQ : w771Q.Prime :=
  prime_power_pocklington_fast w771P 285 w771Q 2 w771PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w771Window : intervalExcluded (w771N+1) w771U :=
  prime_power_adjacent_window w771P 284 w771Q w771N w771U 5 2
    w771PrimeP w771PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w771Complete : intervalExcluded 2 w771U :=
  intervalExcluded_join _ _ _ _ w770Complete w771Window (by decide +kernel)
theorem gap_at_least_three_w771 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w771U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w771Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w771PrimeQ
#print axioms w771Window
#print axioms gap_at_least_three_w771
end Erdos287
