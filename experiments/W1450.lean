module
public import W1449
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1450P : Nat := 20410603
def w1450H : Nat := w1450P^481
def w1450N : Nat := 6*w1450H
def w1450Q : Nat := w1450N-1
def w1450U : Nat := 13590*(w1450Q/5000)
private theorem w1450BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1450BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1450BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1450BasePrime4021 : Nat.Prime 4021 := by norm_num
private theorem w1450BasePrime3401767 : Nat.Prime 3401767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3,2),(47,1),(4021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1450BasePrime2 | exact w1450BasePrime3 | exact w1450BasePrime47 | exact w1450BasePrime4021
  · decide +kernel
private theorem w1450BasePrime20410603 : Nat.Prime 20410603 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(3401767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1450BasePrime2 | exact w1450BasePrime3 | exact w1450BasePrime3401767
  · decide +kernel
theorem w1450PrimeP : w1450P.Prime := w1450BasePrime20410603
theorem w1450PrimeQ : w1450Q.Prime :=
  companion_pair_pocklington w1450P 481 w1450Q w1450N 3 11684 w1450PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1450Window : intervalExcluded (w1450Q+1) w1450U :=
  prime_power_adjacent_window_both w1450Q 0 w1450P 480 w1450Q w1450U 2 16
    w1450PrimeQ w1450PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1450Complete : intervalExcluded 2 w1450U :=
  intervalExcluded_join _ _ _ _ w1449Complete w1450Window (by decide +kernel)
theorem gap_at_least_three_w1450 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1450U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1450Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1450PrimeQ
#print axioms w1450Window
#print axioms gap_at_least_three_w1450
end Erdos287
