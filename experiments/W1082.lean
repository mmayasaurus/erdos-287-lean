module
public import W1081
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1082P : Nat := 383995387
def w1082H : Nat := w1082P^402
def w1082N : Nat := 4*w1082H
def w1082Q : Nat := w1082N+1
def w1082U : Nat := 13590*(w1082N/5000)
private theorem w1082BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1082BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1082BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1082BasePrime1993 : Nat.Prime 1993 := by norm_num
private theorem w1082BasePrime5333269 : Nat.Prime 5333269 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(223,1),(1993,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1082BasePrime2 | exact w1082BasePrime3 | exact w1082BasePrime223 | exact w1082BasePrime1993
  · decide +kernel
private theorem w1082BasePrime21333077 : Nat.Prime 21333077 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5333269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1082BasePrime2 | exact w1082BasePrime5333269
  · decide +kernel
private theorem w1082BasePrime383995387 : Nat.Prime 383995387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(21333077,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1082BasePrime2 | exact w1082BasePrime3 | exact w1082BasePrime21333077
  · decide +kernel
theorem w1082PrimeP : w1082P.Prime := w1082BasePrime383995387
theorem w1082PrimeQ : w1082Q.Prime :=
  prime_power_pocklington_fast w1082P 402 w1082Q 2 w1082PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1082Window : intervalExcluded (w1082N+1) w1082U :=
  prime_power_adjacent_window w1082P 401 w1082Q w1082N w1082U 10 2
    w1082PrimeP w1082PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1082Complete : intervalExcluded 2 w1082U :=
  intervalExcluded_join _ _ _ _ w1081Complete w1082Window (by decide +kernel)
theorem gap_at_least_three_w1082 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1082U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1082Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1082PrimeQ
#print axioms w1082Window
#print axioms gap_at_least_three_w1082
end Erdos287
