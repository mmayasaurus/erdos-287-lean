module
public import W1400
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1401P : Nat := 24167351629
def w1401H : Nat := w1401P^338
def w1401N : Nat := 2*w1401H
def w1401Q : Nat := w1401N-1
def w1401U : Nat := 13590*(w1401Q/5000)
private theorem w1401BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1401BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1401BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1401BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1401BasePrime1657 : Nat.Prime 1657 := by norm_num
private theorem w1401BasePrime1867 : Nat.Prime 1867 := by norm_num
private theorem w1401BasePrime24167351629 : Nat.Prime 24167351629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(31,1),(1657,1),(1867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1401BasePrime2 | exact w1401BasePrime3 | exact w1401BasePrime7 | exact w1401BasePrime31 | exact w1401BasePrime1657 | exact w1401BasePrime1867
  · decide +kernel
theorem w1401PrimeP : w1401P.Prime := w1401BasePrime24167351629
theorem w1401PrimeQ : w1401Q.Prime :=
  companion_pair_pocklington w1401P 338 w1401Q w1401N 15 11661 w1401PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1401Window : intervalExcluded (w1401Q+1) w1401U :=
  prime_power_adjacent_window_both w1401Q 0 w1401P 337 w1401Q w1401U 2 5
    w1401PrimeQ w1401PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1401Complete : intervalExcluded 2 w1401U :=
  intervalExcluded_join _ _ _ _ w1400Complete w1401Window (by decide +kernel)
theorem gap_at_least_three_w1401 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1401U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1401Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1401PrimeQ
#print axioms w1401Window
#print axioms gap_at_least_three_w1401
end Erdos287
