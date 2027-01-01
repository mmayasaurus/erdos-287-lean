module
public import W1733
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1734P : Nat := 14772323
def w1734H : Nat := w1734P^498
def w1734N : Nat := 6*w1734H
def w1734Q : Nat := w1734N-1
def w1734U : Nat := 13590*(w1734Q/5000)
private theorem w1734BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1734BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1734BasePrime38671 : Nat.Prime 38671 := by norm_num
private theorem w1734BasePrime14772323 : Nat.Prime 14772323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(191,1),(38671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1734BasePrime2 | exact w1734BasePrime191 | exact w1734BasePrime38671
  · decide +kernel
theorem w1734PrimeP : w1734P.Prime := w1734BasePrime14772323
theorem w1734PrimeQ : w1734Q.Prime :=
  companion_pair_pocklington w1734P 498 w1734Q w1734N 3 11865 w1734PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1734Window : intervalExcluded (w1734Q+1) w1734U :=
  prime_power_adjacent_window_both w1734Q 0 w1734P 497 w1734Q w1734U 2 16
    w1734PrimeQ w1734PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1734Complete : intervalExcluded 2 w1734U :=
  intervalExcluded_join _ _ _ _ w1733Complete w1734Window (by decide +kernel)
theorem gap_at_least_three_w1734 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1734U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1734Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1734PrimeQ
#print axioms w1734Window
#print axioms gap_at_least_three_w1734
end Erdos287
