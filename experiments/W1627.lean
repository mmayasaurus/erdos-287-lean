module
public import W1626
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1627P : Nat := 42526025383
def w1627H : Nat := w1627P^334
def w1627N : Nat := 2*w1627H
def w1627Q : Nat := w1627N-1
def w1627U : Nat := 13590*(w1627Q/5000)
private theorem w1627BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1627BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1627BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1627BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w1627BasePrime43963 : Nat.Prime 43963 := by norm_num
private theorem w1627BasePrime42526025383 : Nat.Prime 42526025383 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(263,1),(613,1),(43963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1627BasePrime2 | exact w1627BasePrime3 | exact w1627BasePrime263 | exact w1627BasePrime613 | exact w1627BasePrime43963
  · decide +kernel
theorem w1627PrimeP : w1627P.Prime := w1627BasePrime42526025383
theorem w1627PrimeQ : w1627Q.Prime :=
  companion_pair_pocklington w1627P 334 w1627Q w1627N 3 11795 w1627PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1627Window : intervalExcluded (w1627Q+1) w1627U :=
  prime_power_adjacent_window_both w1627Q 0 w1627P 333 w1627Q w1627U 2 5
    w1627PrimeQ w1627PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1627Complete : intervalExcluded 2 w1627U :=
  intervalExcluded_join _ _ _ _ w1626Complete w1627Window (by decide +kernel)
theorem gap_at_least_three_w1627 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1627U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1627Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1627PrimeQ
#print axioms w1627Window
#print axioms gap_at_least_three_w1627
end Erdos287
