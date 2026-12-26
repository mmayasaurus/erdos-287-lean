module
public import W734
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w735P : Nat := 99582499
def w735H : Nat := w735P^423
def w735N : Nat := 6*w735H
def w735Q : Nat := w735N-1
def w735U : Nat := 13590*(w735Q/5000)
private theorem w735BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w735BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w735BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w735BasePrime421 : Nat.Prime 421 := by norm_num
private theorem w735BasePrime773 : Nat.Prime 773 := by norm_num
private theorem w735BasePrime99582499 : Nat.Prime 99582499 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(17,1),(421,1),(773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w735BasePrime2 | exact w735BasePrime3 | exact w735BasePrime17 | exact w735BasePrime421 | exact w735BasePrime773
  · decide +kernel
theorem w735PrimeP : w735P.Prime := w735BasePrime99582499
theorem w735PrimeQ : w735Q.Prime :=
  companion_pair_pocklington w735P 423 w735Q w735N 3 11243 w735PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w735Window : intervalExcluded (w735Q+1) w735U :=
  prime_power_adjacent_window_both w735Q 0 w735P 422 w735Q w735U 2 16
    w735PrimeQ w735PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w735Complete : intervalExcluded 2 w735U :=
  intervalExcluded_join _ _ _ _ w734Complete w735Window (by decide +kernel)
theorem gap_at_least_three_w735 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w735U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w735Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w735PrimeQ
#print axioms w735Window
#print axioms gap_at_least_three_w735
end Erdos287
