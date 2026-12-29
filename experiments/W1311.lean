module
public import W1310
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1311P : Nat := 22790112937
def w1311H : Nat := w1311P^337
def w1311N : Nat := 6*w1311H
def w1311Q : Nat := w1311N-1
def w1311U : Nat := 13590*(w1311Q/5000)
private theorem w1311BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1311BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1311BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w1311BasePrime398819 : Nat.Prime 398819 := by norm_num
private theorem w1311BasePrime22790112937 : Nat.Prime 22790112937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(2381,1),(398819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1311BasePrime2 | exact w1311BasePrime3 | exact w1311BasePrime2381 | exact w1311BasePrime398819
  · decide +kernel
theorem w1311PrimeP : w1311P.Prime := w1311BasePrime22790112937
theorem w1311PrimeQ : w1311Q.Prime :=
  companion_pair_pocklington w1311P 337 w1311Q w1311N 4 11599 w1311PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1311Window : intervalExcluded (w1311Q+1) w1311U :=
  prime_power_adjacent_window_both w1311Q 0 w1311P 336 w1311Q w1311U 2 16
    w1311PrimeQ w1311PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1311Complete : intervalExcluded 2 w1311U :=
  intervalExcluded_join _ _ _ _ w1310Complete w1311Window (by decide +kernel)
theorem gap_at_least_three_w1311 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1311U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1311Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1311PrimeQ
#print axioms w1311Window
#print axioms gap_at_least_three_w1311
end Erdos287
