module
public import W771
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w772P : Nat := 363010273
def w772H : Nat := w772P^396
def w772N : Nat := 2*w772H
def w772Q : Nat := w772N-1
def w772U : Nat := 13590*(w772Q/5000)
private theorem w772BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w772BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w772BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w772BasePrime16229 : Nat.Prime 16229 := by norm_num
private theorem w772BasePrime363010273 : Nat.Prime 363010273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(233,1),(16229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w772BasePrime2 | exact w772BasePrime3 | exact w772BasePrime233 | exact w772BasePrime16229
  · decide +kernel
theorem w772PrimeP : w772P.Prime := w772BasePrime363010273
theorem w772PrimeQ : w772Q.Prime :=
  companion_pair_pocklington w772P 396 w772Q w772N 15 11263 w772PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w772Window : intervalExcluded (w772Q+1) w772U :=
  prime_power_adjacent_window_both w772Q 0 w772P 395 w772Q w772U 2 5
    w772PrimeQ w772PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w772Complete : intervalExcluded 2 w772U :=
  intervalExcluded_join _ _ _ _ w771Complete w772Window (by decide +kernel)
theorem gap_at_least_three_w772 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w772U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w772Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w772PrimeQ
#print axioms w772Window
#print axioms gap_at_least_three_w772
end Erdos287
