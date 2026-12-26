module
public import W752
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w753P : Nat := 66027291779
def w753H : Nat := w753P^313
def w753N : Nat := 6*w753H
def w753Q : Nat := w753N-1
def w753U : Nat := 13590*(w753Q/5000)
private theorem w753BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w753BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w753BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w753BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w753BasePrime304883 : Nat.Prime 304883 := by norm_num
private theorem w753BasePrime66027291779 : Nat.Prime 66027291779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(7,1),(31,1),(499,1),(304883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w753BasePrime2 | exact w753BasePrime7 | exact w753BasePrime31 | exact w753BasePrime499 | exact w753BasePrime304883
  · decide +kernel
theorem w753PrimeP : w753P.Prime := w753BasePrime66027291779
theorem w753PrimeQ : w753Q.Prime :=
  companion_pair_pocklington w753P 313 w753Q w753N 3 11254 w753PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w753Window : intervalExcluded (w753Q+1) w753U :=
  prime_power_adjacent_window_both w753Q 0 w753P 312 w753Q w753U 2 16
    w753PrimeQ w753PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w753Complete : intervalExcluded 2 w753U :=
  intervalExcluded_join _ _ _ _ w752Complete w753Window (by decide +kernel)
theorem gap_at_least_three_w753 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w753U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w753Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w753PrimeQ
#print axioms w753Window
#print axioms gap_at_least_three_w753
end Erdos287
