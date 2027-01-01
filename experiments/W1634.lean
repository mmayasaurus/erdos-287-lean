module
public import W1633
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1634P : Nat := 4463033
def w1634H : Nat := w1634P^534
def w1634N : Nat := 2*w1634H
def w1634Q : Nat := w1634N-1
def w1634U : Nat := 13590*(w1634Q/5000)
private theorem w1634BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1634BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1634BasePrime79697 : Nat.Prime 79697 := by norm_num
private theorem w1634BasePrime4463033 : Nat.Prime 4463033 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(79697,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1634BasePrime2 | exact w1634BasePrime7 | exact w1634BasePrime79697
  · decide +kernel
theorem w1634PrimeP : w1634P.Prime := w1634BasePrime4463033
theorem w1634PrimeQ : w1634Q.Prime :=
  companion_pair_pocklington w1634P 534 w1634Q w1634N 3 11798 w1634PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1634Window : intervalExcluded (w1634Q+1) w1634U :=
  prime_power_adjacent_window_both w1634Q 0 w1634P 533 w1634Q w1634U 2 5
    w1634PrimeQ w1634PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1634Complete : intervalExcluded 2 w1634U :=
  intervalExcluded_join _ _ _ _ w1633Complete w1634Window (by decide +kernel)
theorem gap_at_least_three_w1634 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1634U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1634Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1634PrimeQ
#print axioms w1634Window
#print axioms gap_at_least_three_w1634
end Erdos287
