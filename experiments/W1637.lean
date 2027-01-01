module
public import W1636
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1637P : Nat := 41644843
def w1637H : Nat := w1637P^466
def w1637N : Nat := 6*w1637H
def w1637Q : Nat := w1637N-1
def w1637U : Nat := 13590*(w1637Q/5000)
private theorem w1637BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1637BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1637BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1637BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w1637BasePrime1237 : Nat.Prime 1237 := by norm_num
private theorem w1637BasePrime41644843 : Nat.Prime 41644843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(31,1),(181,1),(1237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1637BasePrime2 | exact w1637BasePrime3 | exact w1637BasePrime31 | exact w1637BasePrime181 | exact w1637BasePrime1237
  · decide +kernel
theorem w1637PrimeP : w1637P.Prime := w1637BasePrime41644843
theorem w1637PrimeQ : w1637Q.Prime :=
  companion_pair_pocklington w1637P 466 w1637Q w1637N 3 11799 w1637PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1637Window : intervalExcluded (w1637Q+1) w1637U :=
  prime_power_adjacent_window_both w1637Q 0 w1637P 465 w1637Q w1637U 2 16
    w1637PrimeQ w1637PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1637Complete : intervalExcluded 2 w1637U :=
  intervalExcluded_join _ _ _ _ w1636Complete w1637Window (by decide +kernel)
theorem gap_at_least_three_w1637 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1637U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1637Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1637PrimeQ
#print axioms w1637Window
#print axioms gap_at_least_three_w1637
end Erdos287
