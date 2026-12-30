module
public import W1389
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1390P : Nat := 125575843
def w1390H : Nat := w1390P^433
def w1390N : Nat := 6*w1390H
def w1390Q : Nat := w1390N-1
def w1390U : Nat := 13590*(w1390Q/5000)
private theorem w1390BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1390BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1390BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1390BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1390BasePrime27943 : Nat.Prime 27943 := by norm_num
private theorem w1390BasePrime125575843 : Nat.Prime 125575843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(3,1),(7,1),(107,1),(27943,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1390BasePrime2 | exact w1390BasePrime3 | exact w1390BasePrime7 | exact w1390BasePrime107 | exact w1390BasePrime27943
  · decide +kernel
theorem w1390PrimeP : w1390P.Prime := w1390BasePrime125575843
theorem w1390PrimeQ : w1390Q.Prime :=
  companion_pair_pocklington w1390P 433 w1390Q w1390N 3 11654 w1390PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1390Window : intervalExcluded (w1390Q+1) w1390U :=
  prime_power_adjacent_window_both w1390Q 0 w1390P 432 w1390Q w1390U 2 16
    w1390PrimeQ w1390PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1390Complete : intervalExcluded 2 w1390U :=
  intervalExcluded_join _ _ _ _ w1389Complete w1390Window (by decide +kernel)
theorem gap_at_least_three_w1390 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1390U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1390Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1390PrimeQ
#print axioms w1390Window
#print axioms gap_at_least_three_w1390
end Erdos287
