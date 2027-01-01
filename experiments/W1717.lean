module
public import W1716
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1717P : Nat := 32670127969879
def w1717H : Nat := w1717P^264
def w1717N : Nat := 2*w1717H
def w1717Q : Nat := w1717N-1
def w1717U : Nat := 13590*(w1717Q/5000)
private theorem w1717BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1717BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1717BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1717BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1717BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1717BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1717BasePrime4153 : Nat.Prime 4153 := by norm_num
private theorem w1717BasePrime2004794303 : Nat.Prime 2004794303 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(29,2),(41,1),(4153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1717BasePrime2 | exact w1717BasePrime7 | exact w1717BasePrime29 | exact w1717BasePrime41 | exact w1717BasePrime4153
  · decide +kernel
private theorem w1717BasePrime4009588607 : Nat.Prime 4009588607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2004794303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1717BasePrime2 | exact w1717BasePrime2004794303
  · decide +kernel
private theorem w1717BasePrime777860189759 : Nat.Prime 777860189759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(97,1),(4009588607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1717BasePrime2 | exact w1717BasePrime97 | exact w1717BasePrime4009588607
  · decide +kernel
private theorem w1717BasePrime32670127969879 : Nat.Prime 32670127969879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(777860189759,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1717BasePrime2 | exact w1717BasePrime3 | exact w1717BasePrime7 | exact w1717BasePrime777860189759
  · decide +kernel
theorem w1717PrimeP : w1717P.Prime := w1717BasePrime32670127969879
theorem w1717PrimeQ : w1717Q.Prime :=
  companion_pair_pocklington w1717P 264 w1717Q w1717N 15 11854 w1717PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1717Window : intervalExcluded (w1717Q+1) w1717U :=
  prime_power_adjacent_window_both w1717Q 0 w1717P 263 w1717Q w1717U 2 5
    w1717PrimeQ w1717PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1717Complete : intervalExcluded 2 w1717U :=
  intervalExcluded_join _ _ _ _ w1716Complete w1717Window (by decide +kernel)
theorem gap_at_least_three_w1717 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1717U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1717Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1717PrimeQ
#print axioms w1717Window
#print axioms gap_at_least_three_w1717
end Erdos287
