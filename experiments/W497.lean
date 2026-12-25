module
public import W496
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w497P : Nat := 258315439
def w497H : Nat := w497P^397
def w497N : Nat := 4*w497H
def w497Q : Nat := w497N+1
def w497U : Nat := 13590*(w497N/5000)
private theorem w497BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w497BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w497BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w497BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w497BasePrime12479 : Nat.Prime 12479 := by norm_num
private theorem w497BasePrime1871851 : Nat.Prime 1871851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,2),(12479,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w497BasePrime2 | exact w497BasePrime3 | exact w497BasePrime5 | exact w497BasePrime12479
  · decide +kernel
private theorem w497BasePrime258315439 : Nat.Prime 258315439 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(1871851,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w497BasePrime2 | exact w497BasePrime3 | exact w497BasePrime23 | exact w497BasePrime1871851
  · decide +kernel
theorem w497PrimeP : w497P.Prime := w497BasePrime258315439
theorem w497PrimeQ : w497Q.Prime :=
  prime_power_pocklington_fast w497P 397 w497Q 2 w497PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w497Window : intervalExcluded (w497N+1) w497U :=
  prime_power_adjacent_window w497P 396 w497Q w497N w497U 10 2
    w497PrimeP w497PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w497Complete : intervalExcluded 2 w497U :=
  intervalExcluded_join _ _ _ _ w496Complete w497Window (by decide +kernel)
theorem gap_at_least_three_w497 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w497U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w497Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w497PrimeQ
#print axioms w497Window
#print axioms gap_at_least_three_w497
end Erdos287
