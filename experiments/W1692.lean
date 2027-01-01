module
public import W1691
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1692P : Nat := 72815441
def w1692H : Nat := w1692P^453
def w1692N : Nat := 6*w1692H
def w1692Q : Nat := w1692N+1
def w1692U : Nat := 13590*(w1692N/5000)
private theorem w1692BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1692BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1692BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1692BasePrime15427 : Nat.Prime 15427 := by norm_num
private theorem w1692BasePrime72815441 : Nat.Prime 72815441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(59,1),(15427,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1692BasePrime2 | exact w1692BasePrime5 | exact w1692BasePrime59 | exact w1692BasePrime15427
  · decide +kernel
theorem w1692PrimeP : w1692P.Prime := w1692BasePrime72815441
theorem w1692PrimeQ : w1692Q.Prime :=
  prime_power_pocklington_fast w1692P 453 w1692Q 2 w1692PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1692Window : intervalExcluded (w1692N+1) w1692U :=
  prime_power_adjacent_window w1692P 452 w1692Q w1692N w1692U 16 2
    w1692PrimeP w1692PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1692Complete : intervalExcluded 2 w1692U :=
  intervalExcluded_join _ _ _ _ w1691Complete w1692Window (by decide +kernel)
theorem gap_at_least_three_w1692 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1692U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1692Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1692PrimeQ
#print axioms w1692Window
#print axioms gap_at_least_three_w1692
end Erdos287
