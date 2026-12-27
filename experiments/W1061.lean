module
public import W1060
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1061P : Nat := 2174204363
def w1061H : Nat := w1061P^369
def w1061N : Nat := 6*w1061H
def w1061Q : Nat := w1061N-1
def w1061U : Nat := 13590*(w1061Q/5000)
private theorem w1061BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1061BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1061BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w1061BasePrime710989 : Nat.Prime 710989 := by norm_num
private theorem w1061BasePrime2174204363 : Nat.Prime 2174204363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(139,1),(710989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1061BasePrime2 | exact w1061BasePrime11 | exact w1061BasePrime139 | exact w1061BasePrime710989
  · decide +kernel
theorem w1061PrimeP : w1061P.Prime := w1061BasePrime2174204363
theorem w1061PrimeQ : w1061Q.Prime :=
  companion_pair_pocklington w1061P 369 w1061Q w1061N 3 11450 w1061PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1061Window : intervalExcluded (w1061Q+1) w1061U :=
  prime_power_adjacent_window_both w1061Q 0 w1061P 368 w1061Q w1061U 2 16
    w1061PrimeQ w1061PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1061Complete : intervalExcluded 2 w1061U :=
  intervalExcluded_join _ _ _ _ w1060Complete w1061Window (by decide +kernel)
theorem gap_at_least_three_w1061 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1061U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1061Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1061PrimeQ
#print axioms w1061Window
#print axioms gap_at_least_three_w1061
end Erdos287
