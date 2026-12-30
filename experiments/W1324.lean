module
public import W1323
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1324P : Nat := 3294397
def w1324H : Nat := w1324P^536
def w1324N : Nat := 2*w1324H
def w1324Q : Nat := w1324N-1
def w1324U : Nat := 13590*(w1324Q/5000)
private theorem w1324BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1324BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1324BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1324BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1324BasePrime769 : Nat.Prime 769 := by norm_num
private theorem w1324BasePrime3294397 : Nat.Prime 3294397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(17,1),(769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1324BasePrime2 | exact w1324BasePrime3 | exact w1324BasePrime7 | exact w1324BasePrime17 | exact w1324BasePrime769
  · decide +kernel
theorem w1324PrimeP : w1324P.Prime := w1324BasePrime3294397
theorem w1324PrimeQ : w1324Q.Prime :=
  companion_pair_pocklington w1324P 536 w1324Q w1324N 9 11608 w1324PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1324Window : intervalExcluded (w1324Q+1) w1324U :=
  prime_power_adjacent_window_both w1324Q 0 w1324P 535 w1324Q w1324U 2 5
    w1324PrimeQ w1324PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1324Complete : intervalExcluded 2 w1324U :=
  intervalExcluded_join _ _ _ _ w1323Complete w1324Window (by decide +kernel)
theorem gap_at_least_three_w1324 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1324U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1324Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1324PrimeQ
#print axioms w1324Window
#print axioms gap_at_least_three_w1324
end Erdos287
