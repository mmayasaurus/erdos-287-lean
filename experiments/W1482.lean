module
public import W1481
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1482P : Nat := 6647741
def w1482H : Nat := w1482P^516
def w1482N : Nat := 2*w1482H
def w1482Q : Nat := w1482N-1
def w1482U : Nat := 13590*(w1482Q/5000)
private theorem w1482BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1482BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1482BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1482BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1482BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1482BasePrime6647741 : Nat.Prime 6647741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(11,2),(41,1),(67,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1482BasePrime2 | exact w1482BasePrime5 | exact w1482BasePrime11 | exact w1482BasePrime41 | exact w1482BasePrime67
  · decide +kernel
theorem w1482PrimeP : w1482P.Prime := w1482BasePrime6647741
theorem w1482PrimeQ : w1482Q.Prime :=
  companion_pair_pocklington w1482P 516 w1482Q w1482N 15 11697 w1482PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1482Window : intervalExcluded (w1482Q+1) w1482U :=
  prime_power_adjacent_window_both w1482Q 0 w1482P 515 w1482Q w1482U 2 5
    w1482PrimeQ w1482PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1482Complete : intervalExcluded 2 w1482U :=
  intervalExcluded_join _ _ _ _ w1481Complete w1482Window (by decide +kernel)
theorem gap_at_least_three_w1482 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1482U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1482Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1482PrimeQ
#print axioms w1482Window
#print axioms gap_at_least_three_w1482
end Erdos287
