module
public import W830
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w831P : Nat := 7221293
def w831H : Nat := w831P^496
def w831N : Nat := 2*w831H
def w831Q : Nat := w831N-1
def w831U : Nat := 13590*(w831Q/5000)
private theorem w831BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w831BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w831BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w831BasePrime7309 : Nat.Prime 7309 := by norm_num
private theorem w831BasePrime7221293 : Nat.Prime 7221293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(19,1),(7309,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w831BasePrime2 | exact w831BasePrime13 | exact w831BasePrime19 | exact w831BasePrime7309
  · decide +kernel
theorem w831PrimeP : w831P.Prime := w831BasePrime7221293
theorem w831PrimeQ : w831Q.Prime :=
  companion_pair_pocklington w831P 496 w831Q w831N 5 11303 w831PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w831Window : intervalExcluded (w831Q+1) w831U :=
  prime_power_adjacent_window_both w831Q 0 w831P 495 w831Q w831U 2 5
    w831PrimeQ w831PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w831Complete : intervalExcluded 2 w831U :=
  intervalExcluded_join _ _ _ _ w830Complete w831Window (by decide +kernel)
theorem gap_at_least_three_w831 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w831U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w831Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w831PrimeQ
#print axioms w831Window
#print axioms gap_at_least_three_w831
end Erdos287
