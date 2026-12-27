module
public import W974
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w975P : Nat := 248595559549
def w975H : Nat := w975P^301
def w975N : Nat := 6*w975H
def w975Q : Nat := w975N-1
def w975U : Nat := 13590*(w975Q/5000)
private theorem w975BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w975BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w975BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w975BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w975BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w975BasePrime88069 : Nat.Prime 88069 := by norm_num
private theorem w975BasePrime10920557 : Nat.Prime 10920557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(31,1),(88069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w975BasePrime2 | exact w975BasePrime31 | exact w975BasePrime88069
  · decide +kernel
private theorem w975BasePrime248595559549 : Nat.Prime 248595559549 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(7,1),(271,1),(10920557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w975BasePrime2 | exact w975BasePrime3 | exact w975BasePrime7 | exact w975BasePrime271 | exact w975BasePrime10920557
  · decide +kernel
theorem w975PrimeP : w975P.Prime := w975BasePrime248595559549
theorem w975PrimeQ : w975Q.Prime :=
  companion_pair_pocklington w975P 301 w975Q w975N 3 11398 w975PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w975Window : intervalExcluded (w975Q+1) w975U :=
  prime_power_adjacent_window_both w975Q 0 w975P 300 w975Q w975U 2 16
    w975PrimeQ w975PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w975Complete : intervalExcluded 2 w975U :=
  intervalExcluded_join _ _ _ _ w974Complete w975Window (by decide +kernel)
theorem gap_at_least_three_w975 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w975U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w975Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w975PrimeQ
#print axioms w975Window
#print axioms gap_at_least_three_w975
end Erdos287
