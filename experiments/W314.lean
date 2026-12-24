module
public import W313
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w314P : Nat := 5602277
def w314H : Nat := w314P^490
def w314N : Nat := 6*w314H
def w314Q : Nat := w314N-1
def w314U : Nat := 13590*(w314Q/5000)
private theorem w314BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w314BasePrime877 : Nat.Prime 877 := by norm_num
private theorem w314BasePrime1597 : Nat.Prime 1597 := by norm_num
private theorem w314BasePrime5602277 : Nat.Prime 5602277 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(877,1),(1597,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w314BasePrime2 | exact w314BasePrime877 | exact w314BasePrime1597
  · decide +kernel
theorem w314PrimeP : w314P.Prime := w314BasePrime5602277
theorem w314PrimeQ : w314Q.Prime :=
  companion_pair_pocklington w314P 490 w314Q w314N 3 10989 w314PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w314Window : intervalExcluded (w314Q+1) w314U :=
  prime_power_adjacent_window_both w314Q 0 w314P 489 w314Q w314U 2 16
    w314PrimeQ w314PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w314Complete : intervalExcluded 2 w314U :=
  intervalExcluded_join _ _ _ _ w313Complete w314Window (by decide +kernel)
theorem gap_at_least_three_w314 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w314U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w314Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w314PrimeQ
#print axioms w314Window
#print axioms gap_at_least_three_w314
end Erdos287
