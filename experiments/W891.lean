module
public import W890
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w891P : Nat := 625051547
def w891H : Nat := w891P^388
def w891N : Nat := 2*w891H
def w891Q : Nat := w891N-1
def w891U : Nat := 13590*(w891Q/5000)
private theorem w891BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w891BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w891BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w891BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w891BasePrime6359 : Nat.Prime 6359 := by norm_num
private theorem w891BasePrime625051547 : Nat.Prime 625051547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,2),(17,1),(59,1),(6359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w891BasePrime2 | exact w891BasePrime7 | exact w891BasePrime17 | exact w891BasePrime59 | exact w891BasePrime6359
  · decide +kernel
theorem w891PrimeP : w891P.Prime := w891BasePrime625051547
theorem w891PrimeQ : w891Q.Prime :=
  companion_pair_pocklington w891P 388 w891Q w891N 11 11340 w891PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w891Window : intervalExcluded (w891Q+1) w891U :=
  prime_power_adjacent_window_both w891Q 0 w891P 387 w891Q w891U 2 5
    w891PrimeQ w891PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w891Complete : intervalExcluded 2 w891U :=
  intervalExcluded_join _ _ _ _ w890Complete w891Window (by decide +kernel)
theorem gap_at_least_three_w891 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w891U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w891Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w891PrimeQ
#print axioms w891Window
#print axioms gap_at_least_three_w891
end Erdos287
