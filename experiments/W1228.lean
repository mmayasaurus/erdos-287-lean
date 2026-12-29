module
public import W1227
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1228P : Nat := 70976747
def w1228H : Nat := w1228P^443
def w1228N : Nat := 6*w1228H
def w1228Q : Nat := w1228N-1
def w1228U : Nat := 13590*(w1228Q/5000)
private theorem w1228BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1228BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1228BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1228BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1228BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1228BasePrime70976747 : Nat.Prime 70976747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(43,1),(149,1),(191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1228BasePrime2 | exact w1228BasePrime29 | exact w1228BasePrime43 | exact w1228BasePrime149 | exact w1228BasePrime191
  · decide +kernel
theorem w1228PrimeP : w1228P.Prime := w1228BasePrime70976747
theorem w1228PrimeQ : w1228Q.Prime :=
  companion_pair_pocklington w1228P 443 w1228Q w1228N 3 11558 w1228PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1228Window : intervalExcluded (w1228Q+1) w1228U :=
  prime_power_adjacent_window_both w1228Q 0 w1228P 442 w1228Q w1228U 2 16
    w1228PrimeQ w1228PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1228Complete : intervalExcluded 2 w1228U :=
  intervalExcluded_join _ _ _ _ w1227Complete w1228Window (by decide +kernel)
theorem gap_at_least_three_w1228 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1228U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1228Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1228PrimeQ
#print axioms w1228Window
#print axioms gap_at_least_three_w1228
end Erdos287
