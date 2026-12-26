module
public import W685
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w686P : Nat := 13603942013
def w686H : Nat := w686P^333
def w686N : Nat := 6*w686H
def w686Q : Nat := w686N-1
def w686U : Nat := 13590*(w686Q/5000)
private theorem w686BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w686BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w686BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w686BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w686BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w686BasePrime5387 : Nat.Prime 5387 := by norm_num
private theorem w686BasePrime178999237 : Nat.Prime 178999237 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(13,1),(71,1),(5387,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w686BasePrime2 | exact w686BasePrime3 | exact w686BasePrime13 | exact w686BasePrime71 | exact w686BasePrime5387
  · decide +kernel
private theorem w686BasePrime13603942013 : Nat.Prime 13603942013 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19,1),(178999237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w686BasePrime2 | exact w686BasePrime19 | exact w686BasePrime178999237
  · decide +kernel
theorem w686PrimeP : w686P.Prime := w686BasePrime13603942013
theorem w686PrimeQ : w686Q.Prime :=
  companion_pair_pocklington w686P 333 w686Q w686N 3 11214 w686PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w686Window : intervalExcluded (w686Q+1) w686U :=
  prime_power_adjacent_window_both w686Q 0 w686P 332 w686Q w686U 2 16
    w686PrimeQ w686PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w686Complete : intervalExcluded 2 w686U :=
  intervalExcluded_join _ _ _ _ w685Complete w686Window (by decide +kernel)
theorem gap_at_least_three_w686 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w686U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w686Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w686PrimeQ
#print axioms w686Window
#print axioms gap_at_least_three_w686
end Erdos287
