module
public import W314
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w315P : Nat := 8283257
def w315H : Nat := w315P^478
def w315N : Nat := 4*w315H
def w315Q : Nat := w315N+1
def w315U : Nat := 13590*(w315N/5000)
private theorem w315BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w315BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w315BasePrime6857 : Nat.Prime 6857 := by norm_num
private theorem w315BasePrime8283257 : Nat.Prime 8283257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(151,1),(6857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w315BasePrime2 | exact w315BasePrime151 | exact w315BasePrime6857
  · decide +kernel
theorem w315PrimeP : w315P.Prime := w315BasePrime8283257
theorem w315PrimeQ : w315Q.Prime :=
  prime_power_pocklington_fast w315P 478 w315Q 2 w315PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w315Window : intervalExcluded (w315N+1) w315U :=
  prime_power_adjacent_window w315P 477 w315Q w315N w315U 10 2
    w315PrimeP w315PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w315Complete : intervalExcluded 2 w315U :=
  intervalExcluded_join _ _ _ _ w314Complete w315Window (by decide +kernel)
theorem gap_at_least_three_w315 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w315U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w315Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w315PrimeQ
#print axioms w315Window
#print axioms gap_at_least_three_w315
end Erdos287
