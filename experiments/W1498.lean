module
public import W1497
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1498P : Nat := 110474577743
def w1498H : Nat := w1498P^319
def w1498N : Nat := 6*w1498H
def w1498Q : Nat := w1498N+1
def w1498U : Nat := 13590*(w1498N/5000)
private theorem w1498BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1498BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1498BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1498BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1498BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1498BasePrime47431 : Nat.Prime 47431 := by norm_num
private theorem w1498BasePrime1904734099 : Nat.Prime 1904734099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(23,1),(97,1),(47431,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1498BasePrime2 | exact w1498BasePrime3 | exact w1498BasePrime23 | exact w1498BasePrime97 | exact w1498BasePrime47431
  · decide +kernel
private theorem w1498BasePrime110474577743 : Nat.Prime 110474577743 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(29,1),(1904734099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1498BasePrime2 | exact w1498BasePrime29 | exact w1498BasePrime1904734099
  · decide +kernel
theorem w1498PrimeP : w1498P.Prime := w1498BasePrime110474577743
theorem w1498PrimeQ : w1498Q.Prime :=
  prime_power_pocklington_fast w1498P 319 w1498Q 2 w1498PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1498Window : intervalExcluded (w1498N+1) w1498U :=
  prime_power_adjacent_window w1498P 318 w1498Q w1498N w1498U 16 2
    w1498PrimeP w1498PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1498Complete : intervalExcluded 2 w1498U :=
  intervalExcluded_join _ _ _ _ w1497Complete w1498Window (by decide +kernel)
theorem gap_at_least_three_w1498 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1498U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1498Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1498PrimeQ
#print axioms w1498Window
#print axioms gap_at_least_three_w1498
end Erdos287
