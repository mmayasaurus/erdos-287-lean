module
public import W564
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w565P : Nat := 41739583
def w565H : Nat := w565P^440
def w565N : Nat := 2*w565H
def w565Q : Nat := w565N-1
def w565U : Nat := 13590*(w565Q/5000)
private theorem w565BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w565BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w565BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w565BasePrime19541 : Nat.Prime 19541 := by norm_num
private theorem w565BasePrime6956597 : Nat.Prime 6956597 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(89,1),(19541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w565BasePrime2 | exact w565BasePrime89 | exact w565BasePrime19541
  · decide +kernel
private theorem w565BasePrime41739583 : Nat.Prime 41739583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(6956597,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w565BasePrime2 | exact w565BasePrime3 | exact w565BasePrime6956597
  · decide +kernel
theorem w565PrimeP : w565P.Prime := w565BasePrime41739583
theorem w565PrimeQ : w565Q.Prime :=
  companion_pair_pocklington w565P 440 w565Q w565N 5 11141 w565PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w565Window : intervalExcluded (w565Q+1) w565U :=
  prime_power_adjacent_window_both w565Q 0 w565P 439 w565Q w565U 2 5
    w565PrimeQ w565PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w565Complete : intervalExcluded 2 w565U :=
  intervalExcluded_join _ _ _ _ w564Complete w565Window (by decide +kernel)
theorem gap_at_least_three_w565 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w565U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w565Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w565PrimeQ
#print axioms w565Window
#print axioms gap_at_least_three_w565
end Erdos287
