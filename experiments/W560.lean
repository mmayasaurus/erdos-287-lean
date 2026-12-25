module
public import W559
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w560P : Nat := 576225087527
def w560H : Nat := w560P^285
def w560N : Nat := 4*w560H
def w560Q : Nat := w560N-1
def w560U : Nat := 13590*(w560Q/5000)
private theorem w560BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w560BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w560BasePrime4337 : Nat.Prime 4337 := by norm_num
private theorem w560BasePrime549019 : Nat.Prime 549019 := by norm_num
private theorem w560BasePrime576225087527 : Nat.Prime 576225087527 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,2),(4337,1),(549019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w560BasePrime2 | exact w560BasePrime11 | exact w560BasePrime4337 | exact w560BasePrime549019
  · decide +kernel
theorem w560PrimeP : w560P.Prime := w560BasePrime576225087527
theorem w560PrimeQ : w560Q.Prime :=
  companion_pair_pocklington w560P 285 w560Q w560N 3 11138 w560PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w560Window : intervalExcluded (w560Q+1) w560U :=
  prime_power_adjacent_window_both w560Q 0 w560P 284 w560Q w560U 2 10
    w560PrimeQ w560PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w560Complete : intervalExcluded 2 w560U :=
  intervalExcluded_join _ _ _ _ w559Complete w560Window (by decide +kernel)
theorem gap_at_least_three_w560 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w560U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w560Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w560PrimeQ
#print axioms w560Window
#print axioms gap_at_least_three_w560
end Erdos287
