module
public import W1206
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1207P : Nat := 53604589262381
def w1207H : Nat := w1207P^253
def w1207N : Nat := 10*w1207H
def w1207Q : Nat := w1207N-1
def w1207U : Nat := 13590*(w1207Q/5000)
private theorem w1207BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1207BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1207BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1207BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1207BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1207BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1207BasePrime715903 : Nat.Prime 715903 := by norm_num
private theorem w1207BasePrime8590837 : Nat.Prime 8590837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(715903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1207BasePrime2 | exact w1207BasePrime3 | exact w1207BasePrime715903
  · decide +kernel
private theorem w1207BasePrime53604589262381 : Nat.Prime 53604589262381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(13,1),(103,1),(233,1),(8590837,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1207BasePrime2 | exact w1207BasePrime5 | exact w1207BasePrime13 | exact w1207BasePrime103 | exact w1207BasePrime233 | exact w1207BasePrime8590837
  · decide +kernel
theorem w1207PrimeP : w1207P.Prime := w1207BasePrime53604589262381
theorem w1207PrimeQ : w1207Q.Prime :=
  companion_pair_pocklington w1207P 253 w1207Q w1207N 15 11543 w1207PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1207Window : intervalExcluded (w1207Q+1) w1207U :=
  prime_power_adjacent_window_both w1207Q 0 w1207P 252 w1207Q w1207U 2 27
    w1207PrimeQ w1207PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1207Complete : intervalExcluded 2 w1207U :=
  intervalExcluded_join _ _ _ _ w1206Complete w1207Window (by decide +kernel)
theorem gap_at_least_three_w1207 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1207U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1207Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1207PrimeQ
#print axioms w1207Window
#print axioms gap_at_least_three_w1207
end Erdos287
