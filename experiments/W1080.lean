module
public import W1079
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1080P : Nat := 265796739433
def w1080H : Nat := w1080P^302
def w1080N : Nat := 6*w1080H
def w1080Q : Nat := w1080N-1
def w1080U : Nat := 13590*(w1080Q/5000)
private theorem w1080BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1080BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1080BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1080BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1080BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w1080BasePrime65651 : Nat.Prime 65651 := by norm_num
private theorem w1080BasePrime265796739433 : Nat.Prime 265796739433 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,2),(7,1),(29,1),(277,1),(65651,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1080BasePrime2 | exact w1080BasePrime3 | exact w1080BasePrime7 | exact w1080BasePrime29 | exact w1080BasePrime277 | exact w1080BasePrime65651
  · decide +kernel
theorem w1080PrimeP : w1080P.Prime := w1080BasePrime265796739433
theorem w1080PrimeQ : w1080Q.Prime :=
  companion_pair_pocklington w1080P 302 w1080Q w1080N 3 11465 w1080PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1080Window : intervalExcluded (w1080Q+1) w1080U :=
  prime_power_adjacent_window_both w1080Q 0 w1080P 301 w1080Q w1080U 2 16
    w1080PrimeQ w1080PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1080Complete : intervalExcluded 2 w1080U :=
  intervalExcluded_join _ _ _ _ w1079Complete w1080Window (by decide +kernel)
theorem gap_at_least_three_w1080 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1080U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1080Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1080PrimeQ
#print axioms w1080Window
#print axioms gap_at_least_three_w1080
end Erdos287
