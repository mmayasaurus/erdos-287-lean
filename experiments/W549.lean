module
public import W548
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w549P : Nat := 1061218519
def w549H : Nat := w549P^371
def w549N : Nat := 8*w549H
def w549Q : Nat := w549N-1
def w549U : Nat := 13590*(w549Q/5000)
private theorem w549BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w549BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w549BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w549BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w549BasePrime26633 : Nat.Prime 26633 := by norm_num
private theorem w549BasePrime1061218519 : Nat.Prime 1061218519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(29,1),(229,1),(26633,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w549BasePrime2 | exact w549BasePrime3 | exact w549BasePrime29 | exact w549BasePrime229 | exact w549BasePrime26633
  · decide +kernel
theorem w549PrimeP : w549P.Prime := w549BasePrime1061218519
theorem w549PrimeQ : w549Q.Prime :=
  companion_pair_pocklington w549P 371 w549Q w549N 4 11128 w549PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w549Window : intervalExcluded (w549Q+1) w549U :=
  prime_power_adjacent_window_both w549Q 0 w549P 370 w549Q w549U 2 21
    w549PrimeQ w549PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w549Complete : intervalExcluded 2 w549U :=
  intervalExcluded_join _ _ _ _ w548Complete w549Window (by decide +kernel)
theorem gap_at_least_three_w549 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w549U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w549Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w549PrimeQ
#print axioms w549Window
#print axioms gap_at_least_three_w549
end Erdos287
