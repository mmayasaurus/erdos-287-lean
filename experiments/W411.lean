module
public import W410
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w411P : Nat := 222953213599
def w411H : Nat := w411P^293
def w411N : Nat := 6*w411H
def w411Q : Nat := w411N-1
def w411U : Nat := 13590*(w411Q/5000)
private theorem w411BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w411BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w411BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w411BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w411BasePrime559049 : Nat.Prime 559049 := by norm_num
private theorem w411BasePrime37158868933 : Nat.Prime 37158868933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(29,1),(191,1),(559049,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w411BasePrime2 | exact w411BasePrime3 | exact w411BasePrime29 | exact w411BasePrime191 | exact w411BasePrime559049
  · decide +kernel
private theorem w411BasePrime222953213599 : Nat.Prime 222953213599 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(37158868933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w411BasePrime2 | exact w411BasePrime3 | exact w411BasePrime37158868933
  · decide +kernel
theorem w411PrimeP : w411P.Prime := w411BasePrime222953213599
theorem w411PrimeQ : w411Q.Prime :=
  companion_pair_pocklington w411P 293 w411Q w411N 3 11050 w411PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w411Window : intervalExcluded (w411Q+1) w411U :=
  prime_power_adjacent_window_both w411Q 0 w411P 292 w411Q w411U 2 16
    w411PrimeQ w411PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w411Complete : intervalExcluded 2 w411U :=
  intervalExcluded_join _ _ _ _ w410Complete w411Window (by decide +kernel)
theorem gap_at_least_three_w411 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w411U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w411Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w411PrimeQ
#print axioms w411Window
#print axioms gap_at_least_three_w411
end Erdos287
