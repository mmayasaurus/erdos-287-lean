module
public import W991
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w992P : Nat := 285050789
def w992H : Nat := w992P^406
def w992N : Nat := 6*w992H
def w992Q : Nat := w992N+1
def w992U : Nat := 13590*(w992N/5000)
private theorem w992BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w992BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w992BasePrime947 : Nat.Prime 947 := by norm_num
private theorem w992BasePrime6841 : Nat.Prime 6841 := by norm_num
private theorem w992BasePrime285050789 : Nat.Prime 285050789 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(947,1),(6841,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w992BasePrime2 | exact w992BasePrime11 | exact w992BasePrime947 | exact w992BasePrime6841
  · decide +kernel
theorem w992PrimeP : w992P.Prime := w992BasePrime285050789
theorem w992PrimeQ : w992Q.Prime :=
  prime_power_pocklington_fast w992P 406 w992Q 2 w992PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w992Window : intervalExcluded (w992N+1) w992U :=
  prime_power_adjacent_window w992P 405 w992Q w992N w992U 16 2
    w992PrimeP w992PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w992Complete : intervalExcluded 2 w992U :=
  intervalExcluded_join _ _ _ _ w991Complete w992Window (by decide +kernel)
theorem gap_at_least_three_w992 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w992U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w992Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w992PrimeQ
#print axioms w992Window
#print axioms gap_at_least_three_w992
end Erdos287
