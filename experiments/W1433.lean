module
public import W1432
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1433P : Nat := 148369349
def w1433H : Nat := w1433P^430
def w1433N : Nat := 6*w1433H
def w1433Q : Nat := w1433N+1
def w1433U : Nat := 13590*(w1433N/5000)
private theorem w1433BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1433BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1433BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w1433BasePrime1933 : Nat.Prime 1933 := by norm_num
private theorem w1433BasePrime148369349 : Nat.Prime 148369349 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(31,1),(619,1),(1933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1433BasePrime2 | exact w1433BasePrime31 | exact w1433BasePrime619 | exact w1433BasePrime1933
  · decide +kernel
theorem w1433PrimeP : w1433P.Prime := w1433BasePrime148369349
theorem w1433PrimeQ : w1433Q.Prime :=
  prime_power_pocklington_fast w1433P 430 w1433Q 2 w1433PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1433Window : intervalExcluded (w1433N+1) w1433U :=
  prime_power_adjacent_window w1433P 429 w1433Q w1433N w1433U 16 2
    w1433PrimeP w1433PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1433Complete : intervalExcluded 2 w1433U :=
  intervalExcluded_join _ _ _ _ w1432Complete w1433Window (by decide +kernel)
theorem gap_at_least_three_w1433 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1433U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1433Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1433PrimeQ
#print axioms w1433Window
#print axioms gap_at_least_three_w1433
end Erdos287
