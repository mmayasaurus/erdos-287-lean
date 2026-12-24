module
public import W320
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w321P : Nat := 481271971
def w321H : Nat := w321P^381
def w321N : Nat := 6*w321H
def w321Q : Nat := w321N+1
def w321U : Nat := 13590*(w321N/5000)
private theorem w321BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w321BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w321BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w321BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w321BasePrime65213 : Nat.Prime 65213 := by norm_num
private theorem w321BasePrime16042399 : Nat.Prime 16042399 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(41,1),(65213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w321BasePrime2 | exact w321BasePrime3 | exact w321BasePrime41 | exact w321BasePrime65213
  · decide +kernel
private theorem w321BasePrime481271971 : Nat.Prime 481271971 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(16042399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w321BasePrime2 | exact w321BasePrime3 | exact w321BasePrime5 | exact w321BasePrime16042399
  · decide +kernel
theorem w321PrimeP : w321P.Prime := w321BasePrime481271971
theorem w321PrimeQ : w321Q.Prime :=
  prime_power_pocklington_fast w321P 381 w321Q 2 w321PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w321Window : intervalExcluded (w321N+1) w321U :=
  prime_power_adjacent_window w321P 380 w321Q w321N w321U 16 2
    w321PrimeP w321PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w321Complete : intervalExcluded 2 w321U :=
  intervalExcluded_join _ _ _ _ w320Complete w321Window (by decide +kernel)
theorem gap_at_least_three_w321 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w321U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w321Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w321PrimeQ
#print axioms w321Window
#print axioms gap_at_least_three_w321
end Erdos287
