module
public import W1033
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1034P : Nat := 12115902597979
def w1034H : Nat := w1034P^263
def w1034N : Nat := 6*w1034H
def w1034Q : Nat := w1034N-1
def w1034U : Nat := 13590*(w1034Q/5000)
private theorem w1034BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1034BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1034BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1034BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1034BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w1034BasePrime307843 : Nat.Prime 307843 := by norm_num
private theorem w1034BasePrime259819493 : Nat.Prime 259819493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(211,1),(307843,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1034BasePrime2 | exact w1034BasePrime211 | exact w1034BasePrime307843
  · decide +kernel
private theorem w1034BasePrime30139061189 : Nat.Prime 30139061189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(259819493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1034BasePrime2 | exact w1034BasePrime29 | exact w1034BasePrime259819493
  · decide +kernel
private theorem w1034BasePrime12115902597979 : Nat.Prime 12115902597979 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(67,1),(30139061189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1034BasePrime2 | exact w1034BasePrime3 | exact w1034BasePrime67 | exact w1034BasePrime30139061189
  · decide +kernel
theorem w1034PrimeP : w1034P.Prime := w1034BasePrime12115902597979
theorem w1034PrimeQ : w1034Q.Prime :=
  companion_pair_pocklington w1034P 263 w1034Q w1034N 3 11435 w1034PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1034Window : intervalExcluded (w1034Q+1) w1034U :=
  prime_power_adjacent_window_both w1034Q 0 w1034P 262 w1034Q w1034U 2 16
    w1034PrimeQ w1034PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1034Complete : intervalExcluded 2 w1034U :=
  intervalExcluded_join _ _ _ _ w1033Complete w1034Window (by decide +kernel)
theorem gap_at_least_three_w1034 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1034U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1034Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1034PrimeQ
#print axioms w1034Window
#print axioms gap_at_least_three_w1034
end Erdos287
