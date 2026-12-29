module
public import W1209
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1210P : Nat := 6680273
def w1210H : Nat := w1210P^509
def w1210N : Nat := 6*w1210H
def w1210Q : Nat := w1210N+1
def w1210U : Nat := 13590*(w1210N/5000)
private theorem w1210BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1210BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w1210BasePrime1163 : Nat.Prime 1163 := by norm_num
private theorem w1210BasePrime6680273 : Nat.Prime 6680273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(359,1),(1163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1210BasePrime2 | exact w1210BasePrime359 | exact w1210BasePrime1163
  · decide +kernel
theorem w1210PrimeP : w1210P.Prime := w1210BasePrime6680273
theorem w1210PrimeQ : w1210Q.Prime :=
  prime_power_pocklington_fast w1210P 509 w1210Q 2 w1210PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1210Window : intervalExcluded (w1210N+1) w1210U :=
  prime_power_adjacent_window w1210P 508 w1210Q w1210N w1210U 16 2
    w1210PrimeP w1210PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1210Complete : intervalExcluded 2 w1210U :=
  intervalExcluded_join _ _ _ _ w1209Complete w1210Window (by decide +kernel)
theorem gap_at_least_three_w1210 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1210U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1210Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1210PrimeQ
#print axioms w1210Window
#print axioms gap_at_least_three_w1210
end Erdos287
