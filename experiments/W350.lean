module
public import W349
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w350P : Nat := 4975963
def w350H : Nat := w350P^495
def w350N : Nat := 2*w350H
def w350Q : Nat := w350N-1
def w350U : Nat := 13590*(w350Q/5000)
private theorem w350BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w350BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w350BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w350BasePrime3083 : Nat.Prime 3083 := by norm_num
private theorem w350BasePrime4975963 : Nat.Prime 4975963 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(269,1),(3083,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w350BasePrime2 | exact w350BasePrime3 | exact w350BasePrime269 | exact w350BasePrime3083
  · decide +kernel
theorem w350PrimeP : w350P.Prime := w350BasePrime4975963
theorem w350PrimeQ : w350Q.Prime :=
  companion_pair_pocklington w350P 495 w350Q w350N 3 11015 w350PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w350Window : intervalExcluded (w350Q+1) w350U :=
  prime_power_adjacent_window_both w350Q 0 w350P 494 w350Q w350U 2 5
    w350PrimeQ w350PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w350Complete : intervalExcluded 2 w350U :=
  intervalExcluded_join _ _ _ _ w349Complete w350Window (by decide +kernel)
theorem gap_at_least_three_w350 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w350U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w350Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w350PrimeQ
#print axioms w350Window
#print axioms gap_at_least_three_w350
end Erdos287
