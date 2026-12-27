module
public import W1105
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1106P : Nat := 27319704431
def w1106H : Nat := w1106P^331
def w1106N : Nat := 8*w1106H
def w1106Q : Nat := w1106N+1
def w1106U : Nat := 13590*(w1106N/5000)
private theorem w1106BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1106BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1106BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1106BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1106BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1106BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1106BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1106BasePrime383 : Nat.Prime 383 := by norm_num
private theorem w1106BasePrime73837039 : Nat.Prime 73837039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(23,1),(127,1),(383,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1106BasePrime2 | exact w1106BasePrime3 | exact w1106BasePrime11 | exact w1106BasePrime23 | exact w1106BasePrime127 | exact w1106BasePrime383
  · decide +kernel
private theorem w1106BasePrime27319704431 : Nat.Prime 27319704431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=26) (factorization:=[(2,1),(5,1),(37,1),(73837039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1106BasePrime2 | exact w1106BasePrime5 | exact w1106BasePrime37 | exact w1106BasePrime73837039
  · decide +kernel
theorem w1106PrimeP : w1106P.Prime := w1106BasePrime27319704431
theorem w1106PrimeQ : w1106Q.Prime :=
  prime_power_pocklington_fast w1106P 331 w1106Q 2 w1106PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1106Window : intervalExcluded (w1106N+1) w1106U :=
  prime_power_adjacent_window w1106P 330 w1106Q w1106N w1106U 21 2
    w1106PrimeP w1106PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1106Complete : intervalExcluded 2 w1106U :=
  intervalExcluded_join _ _ _ _ w1105Complete w1106Window (by decide +kernel)
theorem gap_at_least_three_w1106 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1106U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1106Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1106PrimeQ
#print axioms w1106Window
#print axioms gap_at_least_three_w1106
end Erdos287
