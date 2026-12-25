module
public import W586
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w587P : Nat := 193409389
def w587H : Nat := w587P^405
def w587N : Nat := 2*w587H
def w587Q : Nat := w587N-1
def w587U : Nat := 13590*(w587Q/5000)
private theorem w587BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w587BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w587BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w587BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w587BasePrime439 : Nat.Prime 439 := by norm_num
private theorem w587BasePrime5372483 : Nat.Prime 5372483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(211,1),(439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w587BasePrime2 | exact w587BasePrime29 | exact w587BasePrime211 | exact w587BasePrime439
  · decide +kernel
private theorem w587BasePrime193409389 : Nat.Prime 193409389 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5372483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w587BasePrime2 | exact w587BasePrime3 | exact w587BasePrime5372483
  · decide +kernel
theorem w587PrimeP : w587P.Prime := w587BasePrime193409389
theorem w587PrimeQ : w587Q.Prime :=
  companion_pair_pocklington w587P 405 w587Q w587N 3 11151 w587PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w587Window : intervalExcluded (w587Q+1) w587U :=
  prime_power_adjacent_window_both w587Q 0 w587P 404 w587Q w587U 2 5
    w587PrimeQ w587PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w587Complete : intervalExcluded 2 w587U :=
  intervalExcluded_join _ _ _ _ w586Complete w587Window (by decide +kernel)
theorem gap_at_least_three_w587 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w587U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w587Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w587PrimeQ
#print axioms w587Window
#print axioms gap_at_least_three_w587
end Erdos287
