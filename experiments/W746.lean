module
public import W745
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w746P : Nat := 2691494921
def w746H : Nat := w746P^359
def w746N : Nat := 4*w746H
def w746Q : Nat := w746N-1
def w746U : Nat := 13590*(w746Q/5000)
private theorem w746BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w746BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w746BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w746BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w746BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w746BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w746BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w746BasePrime5607281 : Nat.Prime 5607281 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(7,1),(17,1),(19,1),(31,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w746BasePrime2 | exact w746BasePrime5 | exact w746BasePrime7 | exact w746BasePrime17 | exact w746BasePrime19 | exact w746BasePrime31
  · decide +kernel
private theorem w746BasePrime67287373 : Nat.Prime 67287373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5607281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w746BasePrime2 | exact w746BasePrime3 | exact w746BasePrime5607281
  · decide +kernel
private theorem w746BasePrime2691494921 : Nat.Prime 2691494921 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(67287373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w746BasePrime2 | exact w746BasePrime5 | exact w746BasePrime67287373
  · decide +kernel
theorem w746PrimeP : w746P.Prime := w746BasePrime2691494921
theorem w746PrimeQ : w746Q.Prime :=
  companion_pair_pocklington w746P 359 w746Q w746N 3 11249 w746PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w746Window : intervalExcluded (w746Q+1) w746U :=
  prime_power_adjacent_window_both w746Q 0 w746P 358 w746Q w746U 2 10
    w746PrimeQ w746PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w746Complete : intervalExcluded 2 w746U :=
  intervalExcluded_join _ _ _ _ w745Complete w746Window (by decide +kernel)
theorem gap_at_least_three_w746 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w746U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w746Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w746PrimeQ
#print axioms w746Window
#print axioms gap_at_least_three_w746
end Erdos287
