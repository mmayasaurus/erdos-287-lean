module
public import W1630
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1631P : Nat := 3363421
def w1631H : Nat := w1631P^544
def w1631N : Nat := 2*w1631H
def w1631Q : Nat := w1631N-1
def w1631U : Nat := 13590*(w1631Q/5000)
private theorem w1631BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1631BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1631BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1631BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1631BasePrime1933 : Nat.Prime 1933 := by norm_num
private theorem w1631BasePrime3363421 : Nat.Prime 3363421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(29,1),(1933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1631BasePrime2 | exact w1631BasePrime3 | exact w1631BasePrime5 | exact w1631BasePrime29 | exact w1631BasePrime1933
  · decide +kernel
theorem w1631PrimeP : w1631P.Prime := w1631BasePrime3363421
theorem w1631PrimeQ : w1631Q.Prime :=
  companion_pair_pocklington w1631P 544 w1631Q w1631N 5 11797 w1631PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1631Window : intervalExcluded (w1631Q+1) w1631U :=
  prime_power_adjacent_window_both w1631Q 0 w1631P 543 w1631Q w1631U 2 5
    w1631PrimeQ w1631PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1631Complete : intervalExcluded 2 w1631U :=
  intervalExcluded_join _ _ _ _ w1630Complete w1631Window (by decide +kernel)
theorem gap_at_least_three_w1631 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1631U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1631Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1631PrimeQ
#print axioms w1631Window
#print axioms gap_at_least_three_w1631
end Erdos287
