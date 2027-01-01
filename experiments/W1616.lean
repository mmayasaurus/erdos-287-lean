module
public import W1615
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1616P : Nat := 1827789079
def w1616H : Nat := w1616P^383
def w1616N : Nat := 2*w1616H
def w1616Q : Nat := w1616N-1
def w1616U : Nat := 13590*(w1616Q/5000)
private theorem w1616BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1616BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1616BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1616BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1616BasePrime146669 : Nat.Prime 146669 := by norm_num
private theorem w1616BasePrime1827789079 : Nat.Prime 1827789079 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(31,1),(67,1),(146669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1616BasePrime2 | exact w1616BasePrime3 | exact w1616BasePrime31 | exact w1616BasePrime67 | exact w1616BasePrime146669
  · decide +kernel
theorem w1616PrimeP : w1616P.Prime := w1616BasePrime1827789079
theorem w1616PrimeQ : w1616Q.Prime :=
  companion_pair_pocklington w1616P 383 w1616Q w1616N 3 11786 w1616PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1616Window : intervalExcluded (w1616Q+1) w1616U :=
  prime_power_adjacent_window_both w1616Q 0 w1616P 382 w1616Q w1616U 2 5
    w1616PrimeQ w1616PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1616Complete : intervalExcluded 2 w1616U :=
  intervalExcluded_join _ _ _ _ w1615Complete w1616Window (by decide +kernel)
theorem gap_at_least_three_w1616 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1616U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1616Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1616PrimeQ
#print axioms w1616Window
#print axioms gap_at_least_three_w1616
end Erdos287
