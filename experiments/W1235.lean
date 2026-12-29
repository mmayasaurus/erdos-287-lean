module
public import W1234
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1235P : Nat := 56045453
def w1235H : Nat := w1235P^449
def w1235N : Nat := 4*w1235H
def w1235Q : Nat := w1235N-1
def w1235U : Nat := 13590*(w1235Q/5000)
private theorem w1235BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1235BasePrime1213 : Nat.Prime 1213 := by norm_num
private theorem w1235BasePrime11551 : Nat.Prime 11551 := by norm_num
private theorem w1235BasePrime56045453 : Nat.Prime 56045453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1213,1),(11551,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1235BasePrime2 | exact w1235BasePrime1213 | exact w1235BasePrime11551
  · decide +kernel
theorem w1235PrimeP : w1235P.Prime := w1235BasePrime56045453
theorem w1235PrimeQ : w1235Q.Prime :=
  companion_pair_pocklington w1235P 449 w1235Q w1235N 4 11561 w1235PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1235Window : intervalExcluded (w1235Q+1) w1235U :=
  prime_power_adjacent_window_both w1235Q 0 w1235P 448 w1235Q w1235U 2 10
    w1235PrimeQ w1235PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1235Complete : intervalExcluded 2 w1235U :=
  intervalExcluded_join _ _ _ _ w1234Complete w1235Window (by decide +kernel)
theorem gap_at_least_three_w1235 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1235U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1235Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1235PrimeQ
#print axioms w1235Window
#print axioms gap_at_least_three_w1235
end Erdos287
