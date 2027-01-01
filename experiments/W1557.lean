module
public import W1556
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1557P : Nat := 103467760237
def w1557H : Nat := w1557P^321
def w1557N : Nat := 4*w1557H
def w1557Q : Nat := w1557N+1
def w1557U : Nat := 13590*(w1557N/5000)
private theorem w1557BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1557BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1557BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1557BasePrime449149 : Nat.Prime 449149 := by norm_num
private theorem w1557BasePrime103467760237 : Nat.Prime 103467760237 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,6),(79,1),(449149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1557BasePrime2 | exact w1557BasePrime3 | exact w1557BasePrime79 | exact w1557BasePrime449149
  · decide +kernel
theorem w1557PrimeP : w1557P.Prime := w1557BasePrime103467760237
theorem w1557PrimeQ : w1557Q.Prime :=
  prime_power_pocklington_fast w1557P 321 w1557Q 2 w1557PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1557Window : intervalExcluded (w1557N+1) w1557U :=
  prime_power_adjacent_window w1557P 320 w1557Q w1557N w1557U 10 2
    w1557PrimeP w1557PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1557Complete : intervalExcluded 2 w1557U :=
  intervalExcluded_join _ _ _ _ w1556Complete w1557Window (by decide +kernel)
theorem gap_at_least_three_w1557 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1557U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1557Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1557PrimeQ
#print axioms w1557Window
#print axioms gap_at_least_three_w1557
end Erdos287
