module
public import W1505
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1506P : Nat := 805119891503
def w1506H : Nat := w1506P^296
def w1506N : Nat := 8*w1506H
def w1506Q : Nat := w1506N-1
def w1506U : Nat := 13590*(w1506Q/5000)
private theorem w1506BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1506BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1506BasePrime16141 : Nat.Prime 16141 := by norm_num
private theorem w1506BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1506BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1506BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1506BasePrime331 : Nat.Prime 331 := by norm_num
private theorem w1506BasePrime1084357 : Nat.Prime 1084357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(7,1),(13,1),(331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1506BasePrime2 | exact w1506BasePrime3 | exact w1506BasePrime7 | exact w1506BasePrime13 | exact w1506BasePrime331
  · decide +kernel
private theorem w1506BasePrime805119891503 : Nat.Prime 805119891503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(23,1),(16141,1),(1084357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1506BasePrime2 | exact w1506BasePrime23 | exact w1506BasePrime16141 | exact w1506BasePrime1084357
  · decide +kernel
theorem w1506PrimeP : w1506P.Prime := w1506BasePrime805119891503
theorem w1506PrimeQ : w1506Q.Prime :=
  companion_pair_pocklington w1506P 296 w1506Q w1506N 3 11711 w1506PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1506Window : intervalExcluded (w1506Q+1) w1506U :=
  prime_power_adjacent_window_both w1506Q 0 w1506P 295 w1506Q w1506U 2 21
    w1506PrimeQ w1506PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1506Complete : intervalExcluded 2 w1506U :=
  intervalExcluded_join _ _ _ _ w1505Complete w1506Window (by decide +kernel)
theorem gap_at_least_three_w1506 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1506U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1506Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1506PrimeQ
#print axioms w1506Window
#print axioms gap_at_least_three_w1506
end Erdos287
