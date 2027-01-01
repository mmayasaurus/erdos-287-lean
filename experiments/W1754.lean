module
public import W1753
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1754P : Nat := 7452683423
def w1754H : Nat := w1754P^362
def w1754N : Nat := 4*w1754H
def w1754Q : Nat := w1754N+1
def w1754U : Nat := 13590*(w1754N/5000)
private theorem w1754BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1754BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1754BasePrime12479 : Nat.Prime 12479 := by norm_num
private theorem w1754BasePrime12983 : Nat.Prime 12983 := by norm_num
private theorem w1754BasePrime7452683423 : Nat.Prime 7452683423 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(23,1),(12479,1),(12983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1754BasePrime2 | exact w1754BasePrime23 | exact w1754BasePrime12479 | exact w1754BasePrime12983
  · decide +kernel
theorem w1754PrimeP : w1754P.Prime := w1754BasePrime7452683423
theorem w1754PrimeQ : w1754Q.Prime :=
  prime_power_pocklington_fast w1754P 362 w1754Q 2 w1754PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1754Window : intervalExcluded (w1754N+1) w1754U :=
  prime_power_adjacent_window w1754P 361 w1754Q w1754N w1754U 10 2
    w1754PrimeP w1754PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1754Complete : intervalExcluded 2 w1754U :=
  intervalExcluded_join _ _ _ _ w1753Complete w1754Window (by decide +kernel)
theorem gap_at_least_three_w1754 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1754U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1754Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1754PrimeQ
#print axioms w1754Window
#print axioms gap_at_least_three_w1754
end Erdos287
