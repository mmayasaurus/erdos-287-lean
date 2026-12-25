module
public import W458
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w459P : Nat := 2431201
def w459H : Nat := w459P^522
def w459N : Nat := 2*w459H
def w459Q : Nat := w459N-1
def w459U : Nat := 13590*(w459Q/5000)
private theorem w459BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w459BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w459BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w459BasePrime1013 : Nat.Prime 1013 := by norm_num
private theorem w459BasePrime2431201 : Nat.Prime 2431201 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,1),(5,2),(1013,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w459BasePrime2 | exact w459BasePrime3 | exact w459BasePrime5 | exact w459BasePrime1013
  · decide +kernel
theorem w459PrimeP : w459P.Prime := w459BasePrime2431201
theorem w459PrimeQ : w459Q.Prime :=
  companion_pair_pocklington w459P 522 w459Q w459N 9 11076 w459PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w459Window : intervalExcluded (w459Q+1) w459U :=
  prime_power_adjacent_window_both w459Q 0 w459P 521 w459Q w459U 2 5
    w459PrimeQ w459PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w459Complete : intervalExcluded 2 w459U :=
  intervalExcluded_join _ _ _ _ w458Complete w459Window (by decide +kernel)
theorem gap_at_least_three_w459 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w459U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w459Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w459PrimeQ
#print axioms w459Window
#print axioms gap_at_least_three_w459
end Erdos287
