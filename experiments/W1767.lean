module
public import W1766
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1767P : Nat := 9653981
def w1767H : Nat := w1767P^512
def w1767N : Nat := 2*w1767H
def w1767Q : Nat := w1767N-1
def w1767U : Nat := 13590*(w1767Q/5000)
private theorem w1767BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1767BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1767BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1767BasePrime9851 : Nat.Prime 9851 := by norm_num
private theorem w1767BasePrime9653981 : Nat.Prime 9653981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(7,2),(9851,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1767BasePrime2 | exact w1767BasePrime5 | exact w1767BasePrime7 | exact w1767BasePrime9851
  · decide +kernel
theorem w1767PrimeP : w1767P.Prime := w1767BasePrime9653981
theorem w1767PrimeQ : w1767Q.Prime :=
  companion_pair_pocklington w1767P 512 w1767Q w1767N 21 11882 w1767PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1767Window : intervalExcluded (w1767Q+1) w1767U :=
  prime_power_adjacent_window_both w1767Q 0 w1767P 511 w1767Q w1767U 2 5
    w1767PrimeQ w1767PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1767Complete : intervalExcluded 2 w1767U :=
  intervalExcluded_join _ _ _ _ w1766Complete w1767Window (by decide +kernel)
theorem gap_at_least_three_w1767 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1767U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1767Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1767PrimeQ
#print axioms w1767Window
#print axioms gap_at_least_three_w1767
end Erdos287
