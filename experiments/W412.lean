module
public import W411
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w412P : Nat := 37622357
def w412H : Nat := w412P^439
def w412N : Nat := 4*w412H
def w412Q : Nat := w412N-1
def w412U : Nat := 13590*(w412Q/5000)
private theorem w412BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w412BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w412BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w412BasePrime3037 : Nat.Prime 3037 := by norm_num
private theorem w412BasePrime37622357 : Nat.Prime 37622357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19,1),(163,1),(3037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w412BasePrime2 | exact w412BasePrime19 | exact w412BasePrime163 | exact w412BasePrime3037
  · decide +kernel
theorem w412PrimeP : w412P.Prime := w412BasePrime37622357
theorem w412PrimeQ : w412Q.Prime :=
  companion_pair_pocklington w412P 439 w412Q w412N 4 11051 w412PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w412Window : intervalExcluded (w412Q+1) w412U :=
  prime_power_adjacent_window_both w412Q 0 w412P 438 w412Q w412U 2 10
    w412PrimeQ w412PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w412Complete : intervalExcluded 2 w412U :=
  intervalExcluded_join _ _ _ _ w411Complete w412Window (by decide +kernel)
theorem gap_at_least_three_w412 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w412U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w412Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w412PrimeQ
#print axioms w412Window
#print axioms gap_at_least_three_w412
end Erdos287
