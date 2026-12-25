module
public import W374
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w375P : Nat := 377735023
def w375H : Nat := w375P^387
def w375N : Nat := 2*w375H
def w375Q : Nat := w375N-1
def w375U : Nat := 13590*(w375Q/5000)
private theorem w375BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w375BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w375BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w375BasePrime142757 : Nat.Prime 142757 := by norm_num
private theorem w375BasePrime377735023 : Nat.Prime 377735023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,2),(142757,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w375BasePrime2 | exact w375BasePrime3 | exact w375BasePrime7 | exact w375BasePrime142757
  · decide +kernel
theorem w375PrimeP : w375P.Prime := w375BasePrime377735023
theorem w375PrimeQ : w375Q.Prime :=
  companion_pair_pocklington w375P 387 w375Q w375N 3 11029 w375PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w375Window : intervalExcluded (w375Q+1) w375U :=
  prime_power_adjacent_window_both w375Q 0 w375P 386 w375Q w375U 2 5
    w375PrimeQ w375PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w375Complete : intervalExcluded 2 w375U :=
  intervalExcluded_join _ _ _ _ w374Complete w375Window (by decide +kernel)
theorem gap_at_least_three_w375 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w375U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w375Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w375PrimeQ
#print axioms w375Window
#print axioms gap_at_least_three_w375
end Erdos287
