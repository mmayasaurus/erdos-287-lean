module
public import W1717
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1718P : Nat := 1409648707
def w1718H : Nat := w1718P^390
def w1718N : Nat := 2*w1718H
def w1718Q : Nat := w1718N-1
def w1718U : Nat := 13590*(w1718Q/5000)
private theorem w1718BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1718BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1718BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1718BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1718BasePrime19157 : Nat.Prime 19157 := by norm_num
private theorem w1718BasePrime78313817 : Nat.Prime 78313817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(73,1),(19157,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1718BasePrime2 | exact w1718BasePrime7 | exact w1718BasePrime73 | exact w1718BasePrime19157
  · decide +kernel
private theorem w1718BasePrime1409648707 : Nat.Prime 1409648707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(78313817,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1718BasePrime2 | exact w1718BasePrime3 | exact w1718BasePrime78313817
  · decide +kernel
theorem w1718PrimeP : w1718P.Prime := w1718BasePrime1409648707
theorem w1718PrimeQ : w1718Q.Prime :=
  companion_pair_pocklington w1718P 390 w1718Q w1718N 3 11856 w1718PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1718Window : intervalExcluded (w1718Q+1) w1718U :=
  prime_power_adjacent_window_both w1718Q 0 w1718P 389 w1718Q w1718U 2 5
    w1718PrimeQ w1718PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1718Complete : intervalExcluded 2 w1718U :=
  intervalExcluded_join _ _ _ _ w1717Complete w1718Window (by decide +kernel)
theorem gap_at_least_three_w1718 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1718U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1718Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1718PrimeQ
#print axioms w1718Window
#print axioms gap_at_least_three_w1718
end Erdos287
