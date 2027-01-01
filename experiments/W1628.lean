module
public import W1627
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1628P : Nat := 15889443959
def w1628H : Nat := w1628P^348
def w1628N : Nat := 2*w1628H
def w1628Q : Nat := w1628N-1
def w1628U : Nat := 13590*(w1628Q/5000)
private theorem w1628BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1628BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1628BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1628BasePrime523 : Nat.Prime 523 := by norm_num
private theorem w1628BasePrime11311 : Nat.Prime 11311 := by norm_num
private theorem w1628BasePrime15889443959 : Nat.Prime 15889443959 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(17,1),(79,1),(523,1),(11311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1628BasePrime2 | exact w1628BasePrime17 | exact w1628BasePrime79 | exact w1628BasePrime523 | exact w1628BasePrime11311
  · decide +kernel
theorem w1628PrimeP : w1628P.Prime := w1628BasePrime15889443959
theorem w1628PrimeQ : w1628Q.Prime :=
  companion_pair_pocklington w1628P 348 w1628Q w1628N 9 11795 w1628PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1628Window : intervalExcluded (w1628Q+1) w1628U :=
  prime_power_adjacent_window_both w1628Q 0 w1628P 347 w1628Q w1628U 2 5
    w1628PrimeQ w1628PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1628Complete : intervalExcluded 2 w1628U :=
  intervalExcluded_join _ _ _ _ w1627Complete w1628Window (by decide +kernel)
theorem gap_at_least_three_w1628 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1628U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1628Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1628PrimeQ
#print axioms w1628Window
#print axioms gap_at_least_three_w1628
end Erdos287
