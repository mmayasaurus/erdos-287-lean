module
public import W959
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w960P : Nat := 499843441
def w960H : Nat := w960P^394
def w960N : Nat := 2*w960H
def w960Q : Nat := w960N-1
def w960U : Nat := 13590*(w960Q/5000)
private theorem w960BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w960BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w960BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w960BasePrime231409 : Nat.Prime 231409 := by norm_num
private theorem w960BasePrime499843441 : Nat.Prime 499843441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,3),(5,1),(231409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w960BasePrime2 | exact w960BasePrime3 | exact w960BasePrime5 | exact w960BasePrime231409
  · decide +kernel
theorem w960PrimeP : w960P.Prime := w960BasePrime499843441
theorem w960PrimeQ : w960Q.Prime :=
  companion_pair_pocklington w960P 394 w960Q w960N 11 11388 w960PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w960Window : intervalExcluded (w960Q+1) w960U :=
  prime_power_adjacent_window_both w960Q 0 w960P 393 w960Q w960U 2 5
    w960PrimeQ w960PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w960Complete : intervalExcluded 2 w960U :=
  intervalExcluded_join _ _ _ _ w959Complete w960Window (by decide +kernel)
theorem gap_at_least_three_w960 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w960U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w960Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w960PrimeQ
#print axioms w960Window
#print axioms gap_at_least_three_w960
end Erdos287
