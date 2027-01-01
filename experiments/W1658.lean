module
public import W1657
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1658P : Nat := 128609712733
def w1658H : Nat := w1658P^320
def w1658N : Nat := 8*w1658H
def w1658Q : Nat := w1658N-1
def w1658U : Nat := 13590*(w1658Q/5000)
private theorem w1658BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1658BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1658BasePrime18371 : Nat.Prime 18371 := by norm_num
private theorem w1658BasePrime583391 : Nat.Prime 583391 := by norm_num
private theorem w1658BasePrime128609712733 : Nat.Prime 128609712733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(18371,1),(583391,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1658BasePrime2 | exact w1658BasePrime3 | exact w1658BasePrime18371 | exact w1658BasePrime583391
  · decide +kernel
theorem w1658PrimeP : w1658P.Prime := w1658BasePrime128609712733
theorem w1658PrimeQ : w1658Q.Prime :=
  companion_pair_pocklington w1658P 320 w1658Q w1658N 3 11814 w1658PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1658Window : intervalExcluded (w1658Q+1) w1658U :=
  prime_power_adjacent_window_both w1658Q 0 w1658P 319 w1658Q w1658U 2 21
    w1658PrimeQ w1658PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1658Complete : intervalExcluded 2 w1658U :=
  intervalExcluded_join _ _ _ _ w1657Complete w1658Window (by decide +kernel)
theorem gap_at_least_three_w1658 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1658U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1658Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1658PrimeQ
#print axioms w1658Window
#print axioms gap_at_least_three_w1658
end Erdos287
