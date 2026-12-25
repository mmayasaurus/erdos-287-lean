module
public import W566
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w567P : Nat := 4240501
def w567H : Nat := w567P^506
def w567N : Nat := 2*w567H
def w567Q : Nat := w567N-1
def w567U : Nat := 13590*(w567Q/5000)
private theorem w567BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w567BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w567BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w567BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w567BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w567BasePrime4240501 : Nat.Prime 4240501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,3),(11,1),(257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w567BasePrime2 | exact w567BasePrime3 | exact w567BasePrime5 | exact w567BasePrime11 | exact w567BasePrime257
  · decide +kernel
theorem w567PrimeP : w567P.Prime := w567BasePrime4240501
theorem w567PrimeQ : w567Q.Prime :=
  companion_pair_pocklington w567P 506 w567Q w567N 15 11142 w567PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w567Window : intervalExcluded (w567Q+1) w567U :=
  prime_power_adjacent_window_both w567Q 0 w567P 505 w567Q w567U 2 5
    w567PrimeQ w567PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w567Complete : intervalExcluded 2 w567U :=
  intervalExcluded_join _ _ _ _ w566Complete w567Window (by decide +kernel)
theorem gap_at_least_three_w567 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w567U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w567Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w567PrimeQ
#print axioms w567Window
#print axioms gap_at_least_three_w567
end Erdos287
