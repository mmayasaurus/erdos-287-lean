module
public import W1677
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1678P : Nat := 32254493
def w1678H : Nat := w1678P^474
def w1678N : Nat := 2*w1678H
def w1678Q : Nat := w1678N-1
def w1678U : Nat := 13590*(w1678Q/5000)
private theorem w1678BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1678BasePrime1117 : Nat.Prime 1117 := by norm_num
private theorem w1678BasePrime7219 : Nat.Prime 7219 := by norm_num
private theorem w1678BasePrime32254493 : Nat.Prime 32254493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1117,1),(7219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1678BasePrime2 | exact w1678BasePrime1117 | exact w1678BasePrime7219
  · decide +kernel
theorem w1678PrimeP : w1678P.Prime := w1678BasePrime32254493
theorem w1678PrimeQ : w1678Q.Prime :=
  companion_pair_pocklington w1678P 474 w1678Q w1678N 3 11825 w1678PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1678Window : intervalExcluded (w1678Q+1) w1678U :=
  prime_power_adjacent_window_both w1678Q 0 w1678P 473 w1678Q w1678U 2 5
    w1678PrimeQ w1678PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1678Complete : intervalExcluded 2 w1678U :=
  intervalExcluded_join _ _ _ _ w1677Complete w1678Window (by decide +kernel)
theorem gap_at_least_three_w1678 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1678U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1678Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1678PrimeQ
#print axioms w1678Window
#print axioms gap_at_least_three_w1678
end Erdos287
