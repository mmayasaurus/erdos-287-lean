module
public import W907
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w908P : Nat := 519927953
def w908H : Nat := w908P^392
def w908N : Nat := 2*w908H
def w908Q : Nat := w908N-1
def w908U : Nat := 13590*(w908Q/5000)
private theorem w908BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w908BasePrime1601 : Nat.Prime 1601 := by norm_num
private theorem w908BasePrime20297 : Nat.Prime 20297 := by norm_num
private theorem w908BasePrime519927953 : Nat.Prime 519927953 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(1601,1),(20297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w908BasePrime2 | exact w908BasePrime1601 | exact w908BasePrime20297
  · decide +kernel
theorem w908PrimeP : w908P.Prime := w908BasePrime519927953
theorem w908PrimeQ : w908Q.Prime :=
  companion_pair_pocklington w908P 392 w908Q w908N 21 11352 w908PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w908Window : intervalExcluded (w908Q+1) w908U :=
  prime_power_adjacent_window_both w908Q 0 w908P 391 w908Q w908U 2 5
    w908PrimeQ w908PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w908Complete : intervalExcluded 2 w908U :=
  intervalExcluded_join _ _ _ _ w907Complete w908Window (by decide +kernel)
theorem gap_at_least_three_w908 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w908U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w908Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w908PrimeQ
#print axioms w908Window
#print axioms gap_at_least_three_w908
end Erdos287
