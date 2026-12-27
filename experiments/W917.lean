module
public import W916
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w917P : Nat := 17747635540477
def w917H : Nat := w917P^258
def w917N : Nat := 6*w917H
def w917Q : Nat := w917N-1
def w917U : Nat := 13590*(w917Q/5000)
private theorem w917BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w917BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w917BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w917BasePrime3463 : Nat.Prime 3463 := by norm_num
private theorem w917BasePrime914513 : Nat.Prime 914513 := by norm_num
private theorem w917BasePrime17747635540477 : Nat.Prime 17747635540477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(467,1),(3463,1),(914513,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w917BasePrime2 | exact w917BasePrime3 | exact w917BasePrime467 | exact w917BasePrime3463 | exact w917BasePrime914513
  · decide +kernel
theorem w917PrimeP : w917P.Prime := w917BasePrime17747635540477
theorem w917PrimeQ : w917Q.Prime :=
  companion_pair_pocklington w917P 258 w917Q w917N 3 11359 w917PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w917Window : intervalExcluded (w917Q+1) w917U :=
  prime_power_adjacent_window_both w917Q 0 w917P 257 w917Q w917U 2 16
    w917PrimeQ w917PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w917Complete : intervalExcluded 2 w917U :=
  intervalExcluded_join _ _ _ _ w916Complete w917Window (by decide +kernel)
theorem gap_at_least_three_w917 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w917U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w917Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w917PrimeQ
#print axioms w917Window
#print axioms gap_at_least_three_w917
end Erdos287
