module
public import W1417
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1418P : Nat := 9497079601
def w1418H : Nat := w1418P^352
def w1418N : Nat := 8*w1418H
def w1418Q : Nat := w1418N-1
def w1418U : Nat := 13590*(w1418Q/5000)
private theorem w1418BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1418BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1418BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1418BasePrime989279 : Nat.Prime 989279 := by norm_num
private theorem w1418BasePrime7914233 : Nat.Prime 7914233 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(989279,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1418BasePrime2 | exact w1418BasePrime989279
  · decide +kernel
private theorem w1418BasePrime9497079601 : Nat.Prime 9497079601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=29) (factorization:=[(2,4),(3,1),(5,2),(7914233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1418BasePrime2 | exact w1418BasePrime3 | exact w1418BasePrime5 | exact w1418BasePrime7914233
  · decide +kernel
theorem w1418PrimeP : w1418P.Prime := w1418BasePrime9497079601
theorem w1418PrimeQ : w1418Q.Prime :=
  companion_pair_pocklington w1418P 352 w1418Q w1418N 3 11671 w1418PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1418Window : intervalExcluded (w1418Q+1) w1418U :=
  prime_power_adjacent_window_both w1418Q 0 w1418P 351 w1418Q w1418U 2 21
    w1418PrimeQ w1418PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1418Complete : intervalExcluded 2 w1418U :=
  intervalExcluded_join _ _ _ _ w1417Complete w1418Window (by decide +kernel)
theorem gap_at_least_three_w1418 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1418U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1418Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1418PrimeQ
#print axioms w1418Window
#print axioms gap_at_least_three_w1418
end Erdos287
