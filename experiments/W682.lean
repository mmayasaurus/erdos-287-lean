module
public import W681
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w682P : Nat := 285956533
def w682H : Nat := w682P^399
def w682N : Nat := 6*w682H
def w682Q : Nat := w682N-1
def w682U : Nat := 13590*(w682Q/5000)
private theorem w682BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w682BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w682BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w682BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w682BasePrime661 : Nat.Prime 661 := by norm_num
private theorem w682BasePrime285956533 : Nat.Prime 285956533 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(61,1),(197,1),(661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w682BasePrime2 | exact w682BasePrime3 | exact w682BasePrime61 | exact w682BasePrime197 | exact w682BasePrime661
  · decide +kernel
theorem w682PrimeP : w682P.Prime := w682BasePrime285956533
theorem w682PrimeQ : w682Q.Prime :=
  companion_pair_pocklington w682P 399 w682Q w682N 4 11212 w682PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w682Window : intervalExcluded (w682Q+1) w682U :=
  prime_power_adjacent_window_both w682Q 0 w682P 398 w682Q w682U 2 16
    w682PrimeQ w682PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w682Complete : intervalExcluded 2 w682U :=
  intervalExcluded_join _ _ _ _ w681Complete w682Window (by decide +kernel)
theorem gap_at_least_three_w682 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w682U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w682Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w682PrimeQ
#print axioms w682Window
#print axioms gap_at_least_three_w682
end Erdos287
