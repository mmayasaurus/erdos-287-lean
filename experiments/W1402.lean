module
public import W1401
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1402P : Nat := 60621551
def w1402H : Nat := w1402P^451
def w1402N : Nat := 2*w1402H
def w1402Q : Nat := w1402N+1
def w1402U : Nat := 13590*(w1402N/5000)
private theorem w1402BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1402BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1402BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1402BasePrime110221 : Nat.Prime 110221 := by norm_num
private theorem w1402BasePrime60621551 : Nat.Prime 60621551 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,2),(11,1),(110221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1402BasePrime2 | exact w1402BasePrime5 | exact w1402BasePrime11 | exact w1402BasePrime110221
  · decide +kernel
theorem w1402PrimeP : w1402P.Prime := w1402BasePrime60621551
theorem w1402PrimeQ : w1402Q.Prime :=
  prime_power_pocklington_fast w1402P 451 w1402Q 2 w1402PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1402Window : intervalExcluded (w1402N+1) w1402U :=
  prime_power_adjacent_window w1402P 450 w1402Q w1402N w1402U 5 2
    w1402PrimeP w1402PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1402Complete : intervalExcluded 2 w1402U :=
  intervalExcluded_join _ _ _ _ w1401Complete w1402Window (by decide +kernel)
theorem gap_at_least_three_w1402 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1402U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1402Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1402PrimeQ
#print axioms w1402Window
#print axioms gap_at_least_three_w1402
end Erdos287
