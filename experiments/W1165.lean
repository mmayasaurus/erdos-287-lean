module
public import W1164
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1165P : Nat := 4000813
def w1165H : Nat := w1165P^525
def w1165N : Nat := 6*w1165H
def w1165Q : Nat := w1165N+1
def w1165U : Nat := 13590*(w1165N/5000)
private theorem w1165BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1165BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1165BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1165BasePrime3301 : Nat.Prime 3301 := by norm_num
private theorem w1165BasePrime4000813 : Nat.Prime 4000813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(101,1),(3301,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1165BasePrime2 | exact w1165BasePrime3 | exact w1165BasePrime101 | exact w1165BasePrime3301
  · decide +kernel
theorem w1165PrimeP : w1165P.Prime := w1165BasePrime4000813
theorem w1165PrimeQ : w1165Q.Prime :=
  prime_power_pocklington_fast w1165P 525 w1165Q 2 w1165PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1165Window : intervalExcluded (w1165N+1) w1165U :=
  prime_power_adjacent_window w1165P 524 w1165Q w1165N w1165U 16 2
    w1165PrimeP w1165PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1165Complete : intervalExcluded 2 w1165U :=
  intervalExcluded_join _ _ _ _ w1164Complete w1165Window (by decide +kernel)
theorem gap_at_least_three_w1165 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1165U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1165Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1165PrimeQ
#print axioms w1165Window
#print axioms gap_at_least_three_w1165
end Erdos287
