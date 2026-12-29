module
public import W1230
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1231P : Nat := 63087611
def w1231H : Nat := w1231P^446
def w1231N : Nat := 2*w1231H
def w1231Q : Nat := w1231N-1
def w1231U : Nat := 13590*(w1231Q/5000)
private theorem w1231BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1231BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1231BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1231BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1231BasePrime2767 : Nat.Prime 2767 := by norm_num
private theorem w1231BasePrime6308761 : Nat.Prime 6308761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,1),(5,1),(19,1),(2767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1231BasePrime2 | exact w1231BasePrime3 | exact w1231BasePrime5 | exact w1231BasePrime19 | exact w1231BasePrime2767
  · decide +kernel
private theorem w1231BasePrime63087611 : Nat.Prime 63087611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(6308761,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1231BasePrime2 | exact w1231BasePrime5 | exact w1231BasePrime6308761
  · decide +kernel
theorem w1231PrimeP : w1231P.Prime := w1231BasePrime63087611
theorem w1231PrimeQ : w1231Q.Prime :=
  companion_pair_pocklington w1231P 446 w1231Q w1231N 9 11559 w1231PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1231Window : intervalExcluded (w1231Q+1) w1231U :=
  prime_power_adjacent_window_both w1231Q 0 w1231P 445 w1231Q w1231U 2 5
    w1231PrimeQ w1231PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1231Complete : intervalExcluded 2 w1231U :=
  intervalExcluded_join _ _ _ _ w1230Complete w1231Window (by decide +kernel)
theorem gap_at_least_three_w1231 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1231U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1231Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1231PrimeQ
#print axioms w1231Window
#print axioms gap_at_least_three_w1231
end Erdos287
