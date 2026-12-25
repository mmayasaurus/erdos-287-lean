module
public import W528
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w529P : Nat := 1317863981947
def w529H : Nat := w529P^276
def w529N : Nat := 2*w529H
def w529Q : Nat := w529N-1
def w529U : Nat := 13590*(w529Q/5000)
private theorem w529BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w529BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w529BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w529BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w529BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w529BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w529BasePrime937 : Nat.Prime 937 := by norm_num
private theorem w529BasePrime61199219 : Nat.Prime 61199219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,2),(113,1),(937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w529BasePrime2 | exact w529BasePrime17 | exact w529BasePrime113 | exact w529BasePrime937
  · decide +kernel
private theorem w529BasePrime1317863981947 : Nat.Prime 1317863981947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(37,1),(97,1),(61199219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w529BasePrime2 | exact w529BasePrime3 | exact w529BasePrime37 | exact w529BasePrime97 | exact w529BasePrime61199219
  · decide +kernel
theorem w529PrimeP : w529P.Prime := w529BasePrime1317863981947
theorem w529PrimeQ : w529Q.Prime :=
  companion_pair_pocklington w529P 276 w529Q w529N 9 11115 w529PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w529Window : intervalExcluded (w529Q+1) w529U :=
  prime_power_adjacent_window_both w529Q 0 w529P 275 w529Q w529U 2 5
    w529PrimeQ w529PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w529Complete : intervalExcluded 2 w529U :=
  intervalExcluded_join _ _ _ _ w528Complete w529Window (by decide +kernel)
theorem gap_at_least_three_w529 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w529U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w529Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w529PrimeQ
#print axioms w529Window
#print axioms gap_at_least_three_w529
end Erdos287
