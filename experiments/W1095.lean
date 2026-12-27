module
public import W1094
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1095P : Nat := 2169773
def w1095H : Nat := w1095P^545
def w1095N : Nat := 2*w1095H
def w1095Q : Nat := w1095N+1
def w1095U : Nat := 13590*(w1095N/5000)
private theorem w1095BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1095BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1095BasePrime4483 : Nat.Prime 4483 := by norm_num
private theorem w1095BasePrime2169773 : Nat.Prime 2169773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,2),(4483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1095BasePrime2 | exact w1095BasePrime11 | exact w1095BasePrime4483
  · decide +kernel
theorem w1095PrimeP : w1095P.Prime := w1095BasePrime2169773
theorem w1095PrimeQ : w1095Q.Prime :=
  prime_power_pocklington_fast w1095P 545 w1095Q 2 w1095PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1095Window : intervalExcluded (w1095N+1) w1095U :=
  prime_power_adjacent_window w1095P 544 w1095Q w1095N w1095U 5 2
    w1095PrimeP w1095PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1095Complete : intervalExcluded 2 w1095U :=
  intervalExcluded_join _ _ _ _ w1094Complete w1095Window (by decide +kernel)
theorem gap_at_least_three_w1095 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1095U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1095Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1095PrimeQ
#print axioms w1095Window
#print axioms gap_at_least_three_w1095
end Erdos287
