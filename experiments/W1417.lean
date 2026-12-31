module
public import W1416
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1417P : Nat := 16266617
def w1417H : Nat := w1417P^487
def w1417N : Nat := 6*w1417H
def w1417Q : Nat := w1417N+1
def w1417U : Nat := 13590*(w1417N/5000)
private theorem w1417BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1417BasePrime508331 : Nat.Prime 508331 := by norm_num
private theorem w1417BasePrime1016663 : Nat.Prime 1016663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(508331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1417BasePrime2 | exact w1417BasePrime508331
  · decide +kernel
private theorem w1417BasePrime2033327 : Nat.Prime 2033327 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1016663,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1417BasePrime2 | exact w1417BasePrime1016663
  · decide +kernel
private theorem w1417BasePrime16266617 : Nat.Prime 16266617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(2033327,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1417BasePrime2 | exact w1417BasePrime2033327
  · decide +kernel
theorem w1417PrimeP : w1417P.Prime := w1417BasePrime16266617
theorem w1417PrimeQ : w1417Q.Prime :=
  prime_power_pocklington_fast w1417P 487 w1417Q 2 w1417PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1417Window : intervalExcluded (w1417N+1) w1417U :=
  prime_power_adjacent_window w1417P 486 w1417Q w1417N w1417U 16 2
    w1417PrimeP w1417PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1417Complete : intervalExcluded 2 w1417U :=
  intervalExcluded_join _ _ _ _ w1416Complete w1417Window (by decide +kernel)
theorem gap_at_least_three_w1417 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1417U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1417Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1417PrimeQ
#print axioms w1417Window
#print axioms gap_at_least_three_w1417
end Erdos287
