module
public import W795
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w796P : Nat := 3430499507
def w796H : Nat := w796P^356
def w796N : Nat := 2*w796H
def w796Q : Nat := w796N-1
def w796U : Nat := 13590*(w796Q/5000)
private theorem w796BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w796BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w796BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w796BasePrime14537 : Nat.Prime 14537 := by norm_num
private theorem w796BasePrime35005097 : Nat.Prime 35005097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(43,1),(14537,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w796BasePrime2 | exact w796BasePrime7 | exact w796BasePrime43 | exact w796BasePrime14537
  · decide +kernel
private theorem w796BasePrime3430499507 : Nat.Prime 3430499507 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,2),(35005097,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w796BasePrime2 | exact w796BasePrime7 | exact w796BasePrime35005097
  · decide +kernel
theorem w796PrimeP : w796P.Prime := w796BasePrime3430499507
theorem w796PrimeQ : w796Q.Prime :=
  companion_pair_pocklington w796P 356 w796Q w796N 11 11279 w796PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w796Window : intervalExcluded (w796Q+1) w796U :=
  prime_power_adjacent_window_both w796Q 0 w796P 355 w796Q w796U 2 5
    w796PrimeQ w796PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w796Complete : intervalExcluded 2 w796U :=
  intervalExcluded_join _ _ _ _ w795Complete w796Window (by decide +kernel)
theorem gap_at_least_three_w796 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w796U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w796Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w796PrimeQ
#print axioms w796Window
#print axioms gap_at_least_three_w796
end Erdos287
