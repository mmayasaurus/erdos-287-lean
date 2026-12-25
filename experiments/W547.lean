module
public import W546
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w547P : Nat := 12439187
def w547H : Nat := w547P^472
def w547N : Nat := 2*w547H
def w547Q : Nat := w547N-1
def w547U : Nat := 13590*(w547Q/5000)
private theorem w547BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w547BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w547BasePrime327347 : Nat.Prime 327347 := by norm_num
private theorem w547BasePrime12439187 : Nat.Prime 12439187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(327347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w547BasePrime2 | exact w547BasePrime19 | exact w547BasePrime327347
  · decide +kernel
theorem w547PrimeP : w547P.Prime := w547BasePrime12439187
theorem w547PrimeQ : w547Q.Prime :=
  companion_pair_pocklington w547P 472 w547Q w547N 5 11127 w547PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w547Window : intervalExcluded (w547Q+1) w547U :=
  prime_power_adjacent_window_both w547Q 0 w547P 471 w547Q w547U 2 5
    w547PrimeQ w547PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w547Complete : intervalExcluded 2 w547U :=
  intervalExcluded_join _ _ _ _ w546Complete w547Window (by decide +kernel)
theorem gap_at_least_three_w547 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w547U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w547Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w547PrimeQ
#print axioms w547Window
#print axioms gap_at_least_three_w547
end Erdos287
