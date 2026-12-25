module
public import W592
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w593P : Nat := 11471485987739
def w593H : Nat := w593P^257
def w593N : Nat := 10*w593H
def w593Q : Nat := w593N-1
def w593U : Nat := 13590*(w593Q/5000)
private theorem w593BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w593BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w593BasePrime89491 : Nat.Prime 89491 := by norm_num
private theorem w593BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w593BasePrime104047 : Nat.Prime 104047 := by norm_num
private theorem w593BasePrime9156137 : Nat.Prime 9156137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(104047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w593BasePrime2 | exact w593BasePrime11 | exact w593BasePrime104047
  · decide +kernel
private theorem w593BasePrime11471485987739 : Nat.Prime 11471485987739 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(89491,1),(9156137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w593BasePrime2 | exact w593BasePrime7 | exact w593BasePrime89491 | exact w593BasePrime9156137
  · decide +kernel
theorem w593PrimeP : w593P.Prime := w593BasePrime11471485987739
theorem w593PrimeQ : w593Q.Prime :=
  companion_pair_pocklington w593P 257 w593Q w593N 6 11154 w593PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w593Window : intervalExcluded (w593Q+1) w593U :=
  prime_power_adjacent_window_both w593Q 0 w593P 256 w593Q w593U 2 27
    w593PrimeQ w593PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w593Complete : intervalExcluded 2 w593U :=
  intervalExcluded_join _ _ _ _ w592Complete w593Window (by decide +kernel)
theorem gap_at_least_three_w593 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w593U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w593Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w593PrimeQ
#print axioms w593Window
#print axioms gap_at_least_three_w593
end Erdos287
