module
public import W1410
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1411P : Nat := 182571287
def w1411H : Nat := w1411P^425
def w1411N : Nat := 6*w1411H
def w1411Q : Nat := w1411N-1
def w1411U : Nat := 13590*(w1411Q/5000)
private theorem w1411BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1411BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1411BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1411BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1411BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1411BasePrime2281 : Nat.Prime 2281 := by norm_num
private theorem w1411BasePrime3968941 : Nat.Prime 3968941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(29,1),(2281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1411BasePrime2 | exact w1411BasePrime3 | exact w1411BasePrime5 | exact w1411BasePrime29 | exact w1411BasePrime2281
  · decide +kernel
private theorem w1411BasePrime182571287 : Nat.Prime 182571287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(23,1),(3968941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1411BasePrime2 | exact w1411BasePrime23 | exact w1411BasePrime3968941
  · decide +kernel
theorem w1411PrimeP : w1411P.Prime := w1411BasePrime182571287
theorem w1411PrimeQ : w1411Q.Prime :=
  companion_pair_pocklington w1411P 425 w1411Q w1411N 4 11668 w1411PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1411Window : intervalExcluded (w1411Q+1) w1411U :=
  prime_power_adjacent_window_both w1411Q 0 w1411P 424 w1411Q w1411U 2 16
    w1411PrimeQ w1411PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1411Complete : intervalExcluded 2 w1411U :=
  intervalExcluded_join _ _ _ _ w1410Complete w1411Window (by decide +kernel)
theorem gap_at_least_three_w1411 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1411U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1411Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1411PrimeQ
#print axioms w1411Window
#print axioms gap_at_least_three_w1411
end Erdos287
