module
public import W1095
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1096P : Nat := 4782787
def w1096H : Nat := w1096P^517
def w1096N : Nat := 2*w1096H
def w1096Q : Nat := w1096N-1
def w1096U : Nat := 13590*(w1096Q/5000)
private theorem w1096BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1096BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1096BasePrime797131 : Nat.Prime 797131 := by norm_num
private theorem w1096BasePrime4782787 : Nat.Prime 4782787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(797131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1096BasePrime2 | exact w1096BasePrime3 | exact w1096BasePrime797131
  · decide +kernel
theorem w1096PrimeP : w1096P.Prime := w1096BasePrime4782787
theorem w1096PrimeQ : w1096Q.Prime :=
  companion_pair_pocklington w1096P 517 w1096Q w1096N 3 11474 w1096PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1096Window : intervalExcluded (w1096Q+1) w1096U :=
  prime_power_adjacent_window_both w1096Q 0 w1096P 516 w1096Q w1096U 2 5
    w1096PrimeQ w1096PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1096Complete : intervalExcluded 2 w1096U :=
  intervalExcluded_join _ _ _ _ w1095Complete w1096Window (by decide +kernel)
theorem gap_at_least_three_w1096 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1096U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1096Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1096PrimeQ
#print axioms w1096Window
#print axioms gap_at_least_three_w1096
end Erdos287
