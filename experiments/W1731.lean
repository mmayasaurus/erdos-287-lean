module
public import W1730
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1731P : Nat := 9361237763
def w1731H : Nat := w1731P^358
def w1731N : Nat := 6*w1731H
def w1731Q : Nat := w1731N-1
def w1731U : Nat := 13590*(w1731Q/5000)
private theorem w1731BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1731BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1731BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1731BasePrime859 : Nat.Prime 859 := by norm_num
private theorem w1731BasePrime3347 : Nat.Prime 3347 := by norm_num
private theorem w1731BasePrime126503213 : Nat.Prime 126503213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(859,1),(3347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1731BasePrime2 | exact w1731BasePrime11 | exact w1731BasePrime859 | exact w1731BasePrime3347
  · decide +kernel
private theorem w1731BasePrime9361237763 : Nat.Prime 9361237763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(126503213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1731BasePrime2 | exact w1731BasePrime37 | exact w1731BasePrime126503213
  · decide +kernel
theorem w1731PrimeP : w1731P.Prime := w1731BasePrime9361237763
theorem w1731PrimeQ : w1731Q.Prime :=
  companion_pair_pocklington w1731P 358 w1731Q w1731N 3 11862 w1731PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1731Window : intervalExcluded (w1731Q+1) w1731U :=
  prime_power_adjacent_window_both w1731Q 0 w1731P 357 w1731Q w1731U 2 16
    w1731PrimeQ w1731PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1731Complete : intervalExcluded 2 w1731U :=
  intervalExcluded_join _ _ _ _ w1730Complete w1731Window (by decide +kernel)
theorem gap_at_least_three_w1731 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1731U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1731Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1731PrimeQ
#print axioms w1731Window
#print axioms gap_at_least_three_w1731
end Erdos287
