module
public import W1075
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1076P : Nat := 114255161641
def w1076H : Nat := w1076P^312
def w1076N : Nat := 2*w1076H
def w1076Q : Nat := w1076N-1
def w1076U : Nat := 13590*(w1076Q/5000)
private theorem w1076BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1076BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1076BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1076BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1076BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1076BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1076BasePrime8597 : Nat.Prime 8597 := by norm_num
private theorem w1076BasePrime114255161641 : Nat.Prime 114255161641 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=28) (factorization:=[(2,3),(3,2),(5,1),(19,1),(29,1),(67,1),(8597,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1076BasePrime2 | exact w1076BasePrime3 | exact w1076BasePrime5 | exact w1076BasePrime19 | exact w1076BasePrime29 | exact w1076BasePrime67 | exact w1076BasePrime8597
  · decide +kernel
theorem w1076PrimeP : w1076P.Prime := w1076BasePrime114255161641
theorem w1076PrimeQ : w1076Q.Prime :=
  companion_pair_pocklington w1076P 312 w1076Q w1076N 29 11463 w1076PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1076Window : intervalExcluded (w1076Q+1) w1076U :=
  prime_power_adjacent_window_both w1076Q 0 w1076P 311 w1076Q w1076U 2 5
    w1076PrimeQ w1076PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1076Complete : intervalExcluded 2 w1076U :=
  intervalExcluded_join _ _ _ _ w1075Complete w1076Window (by decide +kernel)
theorem gap_at_least_three_w1076 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1076U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1076Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1076PrimeQ
#print axioms w1076Window
#print axioms gap_at_least_three_w1076
end Erdos287
