module
public import W617
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w618P : Nat := 10745219
def w618H : Nat := w618P^478
def w618N : Nat := 6*w618H
def w618Q : Nat := w618N+1
def w618U : Nat := 13590*(w618N/5000)
private theorem w618BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w618BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w618BasePrime488419 : Nat.Prime 488419 := by norm_num
private theorem w618BasePrime10745219 : Nat.Prime 10745219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(488419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w618BasePrime2 | exact w618BasePrime11 | exact w618BasePrime488419
  · decide +kernel
theorem w618PrimeP : w618P.Prime := w618BasePrime10745219
theorem w618PrimeQ : w618Q.Prime :=
  prime_power_pocklington_fast w618P 478 w618Q 2 w618PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w618Window : intervalExcluded (w618N+1) w618U :=
  prime_power_adjacent_window w618P 477 w618Q w618N w618U 16 2
    w618PrimeP w618PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w618Complete : intervalExcluded 2 w618U :=
  intervalExcluded_join _ _ _ _ w617Complete w618Window (by decide +kernel)
theorem gap_at_least_three_w618 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w618U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w618Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w618PrimeQ
#print axioms w618Window
#print axioms gap_at_least_three_w618
end Erdos287
