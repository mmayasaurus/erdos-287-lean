module
public import W1568
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1569P : Nat := 3102223
def w1569H : Nat := w1569P^545
def w1569N : Nat := 6*w1569H
def w1569Q : Nat := w1569N+1
def w1569U : Nat := 13590*(w1569N/5000)
private theorem w1569BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1569BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1569BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1569BasePrime2707 : Nat.Prime 2707 := by norm_num
private theorem w1569BasePrime3102223 : Nat.Prime 3102223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(191,1),(2707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1569BasePrime2 | exact w1569BasePrime3 | exact w1569BasePrime191 | exact w1569BasePrime2707
  · decide +kernel
theorem w1569PrimeP : w1569P.Prime := w1569BasePrime3102223
theorem w1569PrimeQ : w1569Q.Prime :=
  prime_power_pocklington_fast w1569P 545 w1569Q 2 w1569PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1569Window : intervalExcluded (w1569N+1) w1569U :=
  prime_power_adjacent_window w1569P 544 w1569Q w1569N w1569U 16 2
    w1569PrimeP w1569PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1569Complete : intervalExcluded 2 w1569U :=
  intervalExcluded_join _ _ _ _ w1568Complete w1569Window (by decide +kernel)
theorem gap_at_least_three_w1569 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1569U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1569Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1569PrimeQ
#print axioms w1569Window
#print axioms gap_at_least_three_w1569
end Erdos287
