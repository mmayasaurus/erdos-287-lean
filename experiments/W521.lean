module
public import W520
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w521P : Nat := 3102023
def w521H : Nat := w521P^515
def w521N : Nat := 6*w521H
def w521Q : Nat := w521N-1
def w521U : Nat := 13590*(w521Q/5000)
private theorem w521BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w521BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w521BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w521BasePrime20143 : Nat.Prime 20143 := by norm_num
private theorem w521BasePrime3102023 : Nat.Prime 3102023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(11,1),(20143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w521BasePrime2 | exact w521BasePrime7 | exact w521BasePrime11 | exact w521BasePrime20143
  · decide +kernel
theorem w521PrimeP : w521P.Prime := w521BasePrime3102023
theorem w521PrimeQ : w521Q.Prime :=
  companion_pair_pocklington w521P 515 w521Q w521N 4 11110 w521PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w521Window : intervalExcluded (w521Q+1) w521U :=
  prime_power_adjacent_window_both w521Q 0 w521P 514 w521Q w521U 2 16
    w521PrimeQ w521PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w521Complete : intervalExcluded 2 w521U :=
  intervalExcluded_join _ _ _ _ w520Complete w521Window (by decide +kernel)
theorem gap_at_least_three_w521 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w521U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w521Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w521PrimeQ
#print axioms w521Window
#print axioms gap_at_least_three_w521
end Erdos287
