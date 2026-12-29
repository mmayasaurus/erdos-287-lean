module
public import W1308
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1309P : Nat := 895714699283
def w1309H : Nat := w1309P^292
def w1309N : Nat := 8*w1309H
def w1309Q : Nat := w1309N-1
def w1309U : Nat := 13590*(w1309Q/5000)
private theorem w1309BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1309BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1309BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1309BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1309BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1309BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1309BasePrime12539 : Nat.Prime 12539 := by norm_num
private theorem w1309BasePrime2557957 : Nat.Prime 2557957 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(17,1),(12539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1309BasePrime2 | exact w1309BasePrime3 | exact w1309BasePrime17 | exact w1309BasePrime12539
  · decide +kernel
private theorem w1309BasePrime71622797 : Nat.Prime 71622797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(2557957,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1309BasePrime2 | exact w1309BasePrime7 | exact w1309BasePrime2557957
  · decide +kernel
private theorem w1309BasePrime895714699283 : Nat.Prime 895714699283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,2),(37,1),(71622797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1309BasePrime2 | exact w1309BasePrime13 | exact w1309BasePrime37 | exact w1309BasePrime71622797
  · decide +kernel
theorem w1309PrimeP : w1309P.Prime := w1309BasePrime895714699283
theorem w1309PrimeQ : w1309Q.Prime :=
  companion_pair_pocklington w1309P 292 w1309Q w1309N 3 11598 w1309PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1309Window : intervalExcluded (w1309Q+1) w1309U :=
  prime_power_adjacent_window_both w1309Q 0 w1309P 291 w1309Q w1309U 2 21
    w1309PrimeQ w1309PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1309Complete : intervalExcluded 2 w1309U :=
  intervalExcluded_join _ _ _ _ w1308Complete w1309Window (by decide +kernel)
theorem gap_at_least_three_w1309 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1309U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1309Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1309PrimeQ
#print axioms w1309Window
#print axioms gap_at_least_three_w1309
end Erdos287
