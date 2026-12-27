module
public import W881
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w882P : Nat := 16251756317
def w882H : Nat := w882P^334
def w882N : Nat := 4*w882H
def w882Q : Nat := w882N+1
def w882U : Nat := 13590*(w882N/5000)
private theorem w882BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w882BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w882BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w882BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w882BasePrime53717 : Nat.Prime 53717 := by norm_num
private theorem w882BasePrime61559683 : Nat.Prime 61559683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(191,1),(53717,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w882BasePrime2 | exact w882BasePrime3 | exact w882BasePrime191 | exact w882BasePrime53717
  · decide +kernel
private theorem w882BasePrime4062939079 : Nat.Prime 4062939079 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(11,1),(61559683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w882BasePrime2 | exact w882BasePrime3 | exact w882BasePrime11 | exact w882BasePrime61559683
  · decide +kernel
private theorem w882BasePrime16251756317 : Nat.Prime 16251756317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4062939079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w882BasePrime2 | exact w882BasePrime4062939079
  · decide +kernel
theorem w882PrimeP : w882P.Prime := w882BasePrime16251756317
theorem w882PrimeQ : w882Q.Prime :=
  prime_power_pocklington_fast w882P 334 w882Q 2 w882PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w882Window : intervalExcluded (w882N+1) w882U :=
  prime_power_adjacent_window w882P 333 w882Q w882N w882U 10 2
    w882PrimeP w882PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w882Complete : intervalExcluded 2 w882U :=
  intervalExcluded_join _ _ _ _ w881Complete w882Window (by decide +kernel)
theorem gap_at_least_three_w882 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w882U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w882Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w882PrimeQ
#print axioms w882Window
#print axioms gap_at_least_three_w882
end Erdos287
