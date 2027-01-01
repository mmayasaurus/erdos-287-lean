module
public import W1588
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1589P : Nat := 832721957
def w1589H : Nat := w1589P^397
def w1589N : Nat := 4*w1589H
def w1589Q : Nat := w1589N-1
def w1589U : Nat := 13590*(w1589Q/5000)
private theorem w1589BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1589BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1589BasePrime1163 : Nat.Prime 1163 := by norm_num
private theorem w1589BasePrime16273 : Nat.Prime 16273 := by norm_num
private theorem w1589BasePrime832721957 : Nat.Prime 832721957 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(1163,1),(16273,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1589BasePrime2 | exact w1589BasePrime11 | exact w1589BasePrime1163 | exact w1589BasePrime16273
  · decide +kernel
theorem w1589PrimeP : w1589P.Prime := w1589BasePrime832721957
theorem w1589PrimeQ : w1589Q.Prime :=
  companion_pair_pocklington w1589P 397 w1589Q w1589N 3 11768 w1589PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1589Window : intervalExcluded (w1589Q+1) w1589U :=
  prime_power_adjacent_window_both w1589Q 0 w1589P 396 w1589Q w1589U 2 10
    w1589PrimeQ w1589PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1589Complete : intervalExcluded 2 w1589U :=
  intervalExcluded_join _ _ _ _ w1588Complete w1589Window (by decide +kernel)
theorem gap_at_least_three_w1589 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1589U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1589Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1589PrimeQ
#print axioms w1589Window
#print axioms gap_at_least_three_w1589
end Erdos287
