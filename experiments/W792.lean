module
public import W791
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w792P : Nat := 3304283693869
def w792H : Nat := w792P^271
def w792N : Nat := 10*w792H
def w792Q : Nat := w792N+1
def w792U : Nat := 13590*(w792N/5000)
private theorem w792BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w792BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w792BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w792BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w792BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w792BasePrime19219 : Nat.Prime 19219 := by norm_num
private theorem w792BasePrime3304283693869 : Nat.Prime 3304283693869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,2),(3,2),(53,1),(251,1),(359,1),(19219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w792BasePrime2 | exact w792BasePrime3 | exact w792BasePrime53 | exact w792BasePrime251 | exact w792BasePrime359 | exact w792BasePrime19219
  · decide +kernel
theorem w792PrimeP : w792P.Prime := w792BasePrime3304283693869
theorem w792PrimeQ : w792Q.Prime :=
  prime_power_pocklington_fast w792P 271 w792Q 2 w792PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w792Window : intervalExcluded (w792N+1) w792U :=
  prime_power_adjacent_window w792P 270 w792Q w792N w792U 27 2
    w792PrimeP w792PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w792Complete : intervalExcluded 2 w792U :=
  intervalExcluded_join _ _ _ _ w791Complete w792Window (by decide +kernel)
theorem gap_at_least_three_w792 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w792U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w792Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w792PrimeQ
#print axioms w792Window
#print axioms gap_at_least_three_w792
end Erdos287
