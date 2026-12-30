module
public import W1386
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1387P : Nat := 23273813
def w1387H : Nat := w1387P^476
def w1387N : Nat := 2*w1387H
def w1387Q : Nat := w1387N-1
def w1387U : Nat := 13590*(w1387Q/5000)
private theorem w1387BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1387BasePrime1117 : Nat.Prime 1117 := by norm_num
private theorem w1387BasePrime5209 : Nat.Prime 5209 := by norm_num
private theorem w1387BasePrime23273813 : Nat.Prime 23273813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1117,1),(5209,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1387BasePrime2 | exact w1387BasePrime1117 | exact w1387BasePrime5209
  · decide +kernel
theorem w1387PrimeP : w1387P.Prime := w1387BasePrime23273813
theorem w1387PrimeQ : w1387Q.Prime :=
  companion_pair_pocklington w1387P 476 w1387Q w1387N 5 11651 w1387PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1387Window : intervalExcluded (w1387Q+1) w1387U :=
  prime_power_adjacent_window_both w1387Q 0 w1387P 475 w1387Q w1387U 2 5
    w1387PrimeQ w1387PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1387Complete : intervalExcluded 2 w1387U :=
  intervalExcluded_join _ _ _ _ w1386Complete w1387Window (by decide +kernel)
theorem gap_at_least_three_w1387 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1387U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1387Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1387PrimeQ
#print axioms w1387Window
#print axioms gap_at_least_three_w1387
end Erdos287
