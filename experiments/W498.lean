module
public import W497
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w498P : Nat := 116512493
def w498H : Nat := w498P^414
def w498N : Nat := 6*w498H
def w498Q : Nat := w498N-1
def w498U : Nat := 13590*(w498Q/5000)
private theorem w498BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w498BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w498BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w498BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w498BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w498BasePrime116512493 : Nat.Prime 116512493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(59,1),(113,1),(257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w498BasePrime2 | exact w498BasePrime17 | exact w498BasePrime59 | exact w498BasePrime113 | exact w498BasePrime257
  · decide +kernel
theorem w498PrimeP : w498P.Prime := w498BasePrime116512493
theorem w498PrimeQ : w498Q.Prime :=
  companion_pair_pocklington w498P 414 w498Q w498N 3 11098 w498PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w498Window : intervalExcluded (w498Q+1) w498U :=
  prime_power_adjacent_window_both w498Q 0 w498P 413 w498Q w498U 2 16
    w498PrimeQ w498PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w498Complete : intervalExcluded 2 w498U :=
  intervalExcluded_join _ _ _ _ w497Complete w498Window (by decide +kernel)
theorem gap_at_least_three_w498 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w498U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w498Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w498PrimeQ
#print axioms w498Window
#print axioms gap_at_least_three_w498
end Erdos287
