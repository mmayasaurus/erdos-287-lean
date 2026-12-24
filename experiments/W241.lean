module
public import W240
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w241P : Nat := 9768371
def w241H : Nat := w241P^471
def w241N : Nat := 4*w241H
def w241Q : Nat := w241N-1
def w241U : Nat := 13590*(w241Q/5000)
private theorem w241BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w241BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w241BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w241BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w241BasePrime1553 : Nat.Prime 1553 := by norm_num
private theorem w241BasePrime9768371 : Nat.Prime 9768371 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(5,1),(17,1),(37,1),(1553,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w241BasePrime2 | exact w241BasePrime5 | exact w241BasePrime17 | exact w241BasePrime37 | exact w241BasePrime1553
  · decide +kernel
theorem w241PrimeP : w241P.Prime := w241BasePrime9768371
theorem w241PrimeQ : w241Q.Prime :=
  companion_pair_pocklington w241P 471 w241Q w241N 3 10940 w241PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w241Window : intervalExcluded (w241Q+1) w241U :=
  prime_power_adjacent_window_both w241Q 0 w241P 470 w241Q w241U 2 10
    w241PrimeQ w241PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w241Complete : intervalExcluded 2 w241U :=
  intervalExcluded_join _ _ _ _ w240Complete w241Window (by decide +kernel)
theorem gap_at_least_three_w241 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w241U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w241Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w241PrimeQ
#print axioms w241Window
#print axioms gap_at_least_three_w241
end Erdos287
