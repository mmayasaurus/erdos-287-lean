module
public import W901
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w902P : Nat := 3918869
def w902H : Nat := w902P^518
def w902N : Nat := 2*w902H
def w902Q : Nat := w902N-1
def w902U : Nat := 13590*(w902Q/5000)
private theorem w902BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w902BasePrime979717 : Nat.Prime 979717 := by norm_num
private theorem w902BasePrime3918869 : Nat.Prime 3918869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(979717,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w902BasePrime2 | exact w902BasePrime979717
  · decide +kernel
theorem w902PrimeP : w902P.Prime := w902BasePrime3918869
theorem w902PrimeQ : w902Q.Prime :=
  companion_pair_pocklington w902P 518 w902Q w902N 5 11348 w902PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w902Window : intervalExcluded (w902Q+1) w902U :=
  prime_power_adjacent_window_both w902Q 0 w902P 517 w902Q w902U 2 5
    w902PrimeQ w902PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w902Complete : intervalExcluded 2 w902U :=
  intervalExcluded_join _ _ _ _ w901Complete w902Window (by decide +kernel)
theorem gap_at_least_three_w902 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w902U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w902Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w902PrimeQ
#print axioms w902Window
#print axioms gap_at_least_three_w902
end Erdos287
