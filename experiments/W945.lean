module
public import W944
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w945P : Nat := 11884133
def w945H : Nat := w945P^484
def w945N : Nat := 2*w945H
def w945Q : Nat := w945N-1
def w945U : Nat := 13590*(w945Q/5000)
private theorem w945BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w945BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w945BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w945BasePrime509 : Nat.Prime 509 := by norm_num
private theorem w945BasePrime11884133 : Nat.Prime 11884133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(449,1),(509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w945BasePrime2 | exact w945BasePrime13 | exact w945BasePrime449 | exact w945BasePrime509
  · decide +kernel
theorem w945PrimeP : w945P.Prime := w945BasePrime11884133
theorem w945PrimeQ : w945Q.Prime :=
  companion_pair_pocklington w945P 484 w945Q w945N 5 11378 w945PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w945Window : intervalExcluded (w945Q+1) w945U :=
  prime_power_adjacent_window_both w945Q 0 w945P 483 w945Q w945U 2 5
    w945PrimeQ w945PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w945Complete : intervalExcluded 2 w945U :=
  intervalExcluded_join _ _ _ _ w944Complete w945Window (by decide +kernel)
theorem gap_at_least_three_w945 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w945U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w945Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w945PrimeQ
#print axioms w945Window
#print axioms gap_at_least_three_w945
end Erdos287
