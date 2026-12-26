module
public import W732
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w733P : Nat := 1472032033
def w733H : Nat := w733P^369
def w733N : Nat := 6*w733H
def w733Q : Nat := w733N+1
def w733U : Nat := 13590*(w733N/5000)
private theorem w733BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w733BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w733BasePrime1187 : Nat.Prime 1187 := by norm_num
private theorem w733BasePrime2153 : Nat.Prime 2153 := by norm_num
private theorem w733BasePrime15333667 : Nat.Prime 15333667 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(1187,1),(2153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w733BasePrime2 | exact w733BasePrime3 | exact w733BasePrime1187 | exact w733BasePrime2153
  · decide +kernel
private theorem w733BasePrime1472032033 : Nat.Prime 1472032033 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(15333667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w733BasePrime2 | exact w733BasePrime3 | exact w733BasePrime15333667
  · decide +kernel
theorem w733PrimeP : w733P.Prime := w733BasePrime1472032033
theorem w733PrimeQ : w733Q.Prime :=
  prime_power_pocklington_fast w733P 369 w733Q 2 w733PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w733Window : intervalExcluded (w733N+1) w733U :=
  prime_power_adjacent_window w733P 368 w733Q w733N w733U 16 2
    w733PrimeP w733PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w733Complete : intervalExcluded 2 w733U :=
  intervalExcluded_join _ _ _ _ w732Complete w733Window (by decide +kernel)
theorem gap_at_least_three_w733 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w733U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w733Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w733PrimeQ
#print axioms w733Window
#print axioms gap_at_least_three_w733
end Erdos287
