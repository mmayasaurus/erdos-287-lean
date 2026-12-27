module
public import W1054
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1055P : Nat := 34219262047
def w1055H : Nat := w1055P^327
def w1055N : Nat := 4*w1055H
def w1055Q : Nat := w1055N+1
def w1055U : Nat := 13590*(w1055N/5000)
private theorem w1055BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1055BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1055BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1055BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1055BasePrime1201 : Nat.Prime 1201 := by norm_num
private theorem w1055BasePrime2647 : Nat.Prime 2647 := by norm_num
private theorem w1055BasePrime247965667 : Nat.Prime 247965667 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(1201,1),(2647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1055BasePrime2 | exact w1055BasePrime3 | exact w1055BasePrime13 | exact w1055BasePrime1201 | exact w1055BasePrime2647
  · decide +kernel
private theorem w1055BasePrime34219262047 : Nat.Prime 34219262047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(247965667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1055BasePrime2 | exact w1055BasePrime3 | exact w1055BasePrime23 | exact w1055BasePrime247965667
  · decide +kernel
theorem w1055PrimeP : w1055P.Prime := w1055BasePrime34219262047
theorem w1055PrimeQ : w1055Q.Prime :=
  prime_power_pocklington_fast w1055P 327 w1055Q 2 w1055PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1055Window : intervalExcluded (w1055N+1) w1055U :=
  prime_power_adjacent_window w1055P 326 w1055Q w1055N w1055U 10 2
    w1055PrimeP w1055PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1055Complete : intervalExcluded 2 w1055U :=
  intervalExcluded_join _ _ _ _ w1054Complete w1055Window (by decide +kernel)
theorem gap_at_least_three_w1055 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1055U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1055Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1055PrimeQ
#print axioms w1055Window
#print axioms gap_at_least_three_w1055
end Erdos287
