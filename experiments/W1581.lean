module
public import W1580
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1581P : Nat := 12874387
def w1581H : Nat := w1581P^498
def w1581N : Nat := 2*w1581H
def w1581Q : Nat := w1581N-1
def w1581U : Nat := 13590*(w1581Q/5000)
private theorem w1581BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1581BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1581BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1581BasePrime306533 : Nat.Prime 306533 := by norm_num
private theorem w1581BasePrime12874387 : Nat.Prime 12874387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(306533,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1581BasePrime2 | exact w1581BasePrime3 | exact w1581BasePrime7 | exact w1581BasePrime306533
  · decide +kernel
theorem w1581PrimeP : w1581P.Prime := w1581BasePrime12874387
theorem w1581PrimeQ : w1581Q.Prime :=
  companion_pair_pocklington w1581P 498 w1581Q w1581N 3 11764 w1581PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1581Window : intervalExcluded (w1581Q+1) w1581U :=
  prime_power_adjacent_window_both w1581Q 0 w1581P 497 w1581Q w1581U 2 5
    w1581PrimeQ w1581PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1581Complete : intervalExcluded 2 w1581U :=
  intervalExcluded_join _ _ _ _ w1580Complete w1581Window (by decide +kernel)
theorem gap_at_least_three_w1581 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1581U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1581Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1581PrimeQ
#print axioms w1581Window
#print axioms gap_at_least_three_w1581
end Erdos287
