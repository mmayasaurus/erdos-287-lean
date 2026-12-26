module
public import W717
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w718P : Nat := 116869553
def w718H : Nat := w718P^419
def w718N : Nat := 6*w718H
def w718Q : Nat := w718N-1
def w718U : Nat := 13590*(w718Q/5000)
private theorem w718BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w718BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w718BasePrime15641 : Nat.Prime 15641 := by norm_num
private theorem w718BasePrime116869553 : Nat.Prime 116869553 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(467,1),(15641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w718BasePrime2 | exact w718BasePrime467 | exact w718BasePrime15641
  · decide +kernel
theorem w718PrimeP : w718P.Prime := w718BasePrime116869553
theorem w718PrimeQ : w718Q.Prime :=
  companion_pair_pocklington w718P 419 w718Q w718N 4 11233 w718PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w718Window : intervalExcluded (w718Q+1) w718U :=
  prime_power_adjacent_window_both w718Q 0 w718P 418 w718Q w718U 2 16
    w718PrimeQ w718PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w718Complete : intervalExcluded 2 w718U :=
  intervalExcluded_join _ _ _ _ w717Complete w718Window (by decide +kernel)
theorem gap_at_least_three_w718 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w718U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w718Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w718PrimeQ
#print axioms w718Window
#print axioms gap_at_least_three_w718
end Erdos287
