module
public import W1755
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1756P : Nat := 9856789
def w1756H : Nat := w1756P^511
def w1756N : Nat := 6*w1756H
def w1756Q : Nat := w1756N-1
def w1756U : Nat := 13590*(w1756Q/5000)
private theorem w1756BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1756BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1756BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1756BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1756BasePrime503 : Nat.Prime 503 := by norm_num
private theorem w1756BasePrime9856789 : Nat.Prime 9856789 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(23,1),(71,1),(503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1756BasePrime2 | exact w1756BasePrime3 | exact w1756BasePrime23 | exact w1756BasePrime71 | exact w1756BasePrime503
  · decide +kernel
theorem w1756PrimeP : w1756P.Prime := w1756BasePrime9856789
theorem w1756PrimeQ : w1756Q.Prime :=
  companion_pair_pocklington w1756P 511 w1756Q w1756N 3 11876 w1756PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1756Window : intervalExcluded (w1756Q+1) w1756U :=
  prime_power_adjacent_window_both w1756Q 0 w1756P 510 w1756Q w1756U 2 16
    w1756PrimeQ w1756PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1756Complete : intervalExcluded 2 w1756U :=
  intervalExcluded_join _ _ _ _ w1755Complete w1756Window (by decide +kernel)
theorem gap_at_least_three_w1756 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1756U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1756Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1756PrimeQ
#print axioms w1756Window
#print axioms gap_at_least_three_w1756
end Erdos287
