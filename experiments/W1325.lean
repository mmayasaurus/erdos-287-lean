module
public import W1324
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1325P : Nat := 7869881413
def w1325H : Nat := w1325P^353
def w1325N : Nat := 6*w1325H
def w1325Q : Nat := w1325N+1
def w1325U : Nat := 13590*(w1325N/5000)
private theorem w1325BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1325BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1325BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1325BasePrime315907 : Nat.Prime 315907 := by norm_num
private theorem w1325BasePrime1263629 : Nat.Prime 1263629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(315907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1325BasePrime2 | exact w1325BasePrime315907
  · decide +kernel
private theorem w1325BasePrime7869881413 : Nat.Prime 7869881413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(173,1),(1263629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1325BasePrime2 | exact w1325BasePrime3 | exact w1325BasePrime173 | exact w1325BasePrime1263629
  · decide +kernel
theorem w1325PrimeP : w1325P.Prime := w1325BasePrime7869881413
theorem w1325PrimeQ : w1325Q.Prime :=
  prime_power_pocklington_fast w1325P 353 w1325Q 2 w1325PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1325Window : intervalExcluded (w1325N+1) w1325U :=
  prime_power_adjacent_window w1325P 352 w1325Q w1325N w1325U 16 2
    w1325PrimeP w1325PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1325Complete : intervalExcluded 2 w1325U :=
  intervalExcluded_join _ _ _ _ w1324Complete w1325Window (by decide +kernel)
theorem gap_at_least_three_w1325 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1325U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1325Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1325PrimeQ
#print axioms w1325Window
#print axioms gap_at_least_three_w1325
end Erdos287
