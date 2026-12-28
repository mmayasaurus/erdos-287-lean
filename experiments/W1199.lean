module
public import W1198
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1199P : Nat := 146566169957
def w1199H : Nat := w1199P^311
def w1199N : Nat := 6*w1199H
def w1199Q : Nat := w1199N-1
def w1199U : Nat := 13590*(w1199Q/5000)
private theorem w1199BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1199BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1199BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1199BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1199BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1199BasePrime4973 : Nat.Prime 4973 := by norm_num
private theorem w1199BasePrime33895969 : Nat.Prime 33895969 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,1),(71,1),(4973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1199BasePrime2 | exact w1199BasePrime3 | exact w1199BasePrime71 | exact w1199BasePrime4973
  · decide +kernel
private theorem w1199BasePrime146566169957 : Nat.Prime 146566169957 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23,1),(47,1),(33895969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1199BasePrime2 | exact w1199BasePrime23 | exact w1199BasePrime47 | exact w1199BasePrime33895969
  · decide +kernel
theorem w1199PrimeP : w1199P.Prime := w1199BasePrime146566169957
theorem w1199PrimeQ : w1199Q.Prime :=
  companion_pair_pocklington w1199P 311 w1199Q w1199N 3 11540 w1199PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1199Window : intervalExcluded (w1199Q+1) w1199U :=
  prime_power_adjacent_window_both w1199Q 0 w1199P 310 w1199Q w1199U 2 16
    w1199PrimeQ w1199PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1199Complete : intervalExcluded 2 w1199U :=
  intervalExcluded_join _ _ _ _ w1198Complete w1199Window (by decide +kernel)
theorem gap_at_least_three_w1199 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1199U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1199Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1199PrimeQ
#print axioms w1199Window
#print axioms gap_at_least_three_w1199
end Erdos287
