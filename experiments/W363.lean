module
public import W362
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w363P : Nat := 56196209
def w363H : Nat := w363P^428
def w363N : Nat := 2*w363H
def w363Q : Nat := w363N-1
def w363U : Nat := 13590*(w363Q/5000)
private theorem w363BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w363BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w363BasePrime74729 : Nat.Prime 74729 := by norm_num
private theorem w363BasePrime56196209 : Nat.Prime 56196209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(47,1),(74729,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w363BasePrime2 | exact w363BasePrime47 | exact w363BasePrime74729
  · decide +kernel
theorem w363PrimeP : w363P.Prime := w363BasePrime56196209
theorem w363PrimeQ : w363Q.Prime :=
  companion_pair_pocklington w363P 428 w363Q w363N 11 11021 w363PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w363Window : intervalExcluded (w363Q+1) w363U :=
  prime_power_adjacent_window_both w363Q 0 w363P 427 w363Q w363U 2 5
    w363PrimeQ w363PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w363Complete : intervalExcluded 2 w363U :=
  intervalExcluded_join _ _ _ _ w362Complete w363Window (by decide +kernel)
theorem gap_at_least_three_w363 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w363U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w363Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w363PrimeQ
#print axioms w363Window
#print axioms gap_at_least_three_w363
end Erdos287
