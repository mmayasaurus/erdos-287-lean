module
public import W696
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w697P : Nat := 1572287
def w697H : Nat := w697P^545
def w697N : Nat := 4*w697H
def w697Q : Nat := w697N-1
def w697U : Nat := 13590*(w697Q/5000)
private theorem w697BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w697BasePrime839 : Nat.Prime 839 := by norm_num
private theorem w697BasePrime937 : Nat.Prime 937 := by norm_num
private theorem w697BasePrime1572287 : Nat.Prime 1572287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(839,1),(937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w697BasePrime2 | exact w697BasePrime839 | exact w697BasePrime937
  · decide +kernel
theorem w697PrimeP : w697P.Prime := w697BasePrime1572287
theorem w697PrimeQ : w697Q.Prime :=
  companion_pair_pocklington w697P 545 w697Q w697N 3 11222 w697PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w697Window : intervalExcluded (w697Q+1) w697U :=
  prime_power_adjacent_window_both w697Q 0 w697P 544 w697Q w697U 2 10
    w697PrimeQ w697PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w697Complete : intervalExcluded 2 w697U :=
  intervalExcluded_join _ _ _ _ w696Complete w697Window (by decide +kernel)
theorem gap_at_least_three_w697 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w697U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w697Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w697PrimeQ
#print axioms w697Window
#print axioms gap_at_least_three_w697
end Erdos287
