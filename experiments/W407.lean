module
public import W406
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w407P : Nat := 2772102023
def w407H : Nat := w407P^352
def w407N : Nat := 8*w407H
def w407Q : Nat := w407N-1
def w407U : Nat := 13590*(w407Q/5000)
private theorem w407BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w407BasePrime6047 : Nat.Prime 6047 := by norm_num
private theorem w407BasePrime229213 : Nat.Prime 229213 := by norm_num
private theorem w407BasePrime2772102023 : Nat.Prime 2772102023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(6047,1),(229213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w407BasePrime2 | exact w407BasePrime6047 | exact w407BasePrime229213
  · decide +kernel
theorem w407PrimeP : w407P.Prime := w407BasePrime2772102023
theorem w407PrimeQ : w407Q.Prime :=
  companion_pair_pocklington w407P 352 w407Q w407N 3 11046 w407PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w407Window : intervalExcluded (w407Q+1) w407U :=
  prime_power_adjacent_window_both w407Q 0 w407P 351 w407Q w407U 2 21
    w407PrimeQ w407PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w407Complete : intervalExcluded 2 w407U :=
  intervalExcluded_join _ _ _ _ w406Complete w407Window (by decide +kernel)
theorem gap_at_least_three_w407 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w407U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w407Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w407PrimeQ
#print axioms w407Window
#print axioms gap_at_least_three_w407
end Erdos287
