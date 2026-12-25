module
public import W572
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w573P : Nat := 2133289
def w573H : Nat := w573P^530
def w573N : Nat := 2*w573H
def w573Q : Nat := w573N-1
def w573U : Nat := 13590*(w573Q/5000)
private theorem w573BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w573BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w573BasePrime29629 : Nat.Prime 29629 := by norm_num
private theorem w573BasePrime2133289 : Nat.Prime 2133289 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,2),(29629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w573BasePrime2 | exact w573BasePrime3 | exact w573BasePrime29629
  · decide +kernel
theorem w573PrimeP : w573P.Prime := w573BasePrime2133289
theorem w573PrimeQ : w573Q.Prime :=
  companion_pair_pocklington w573P 530 w573Q w573N 5 11146 w573PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w573Window : intervalExcluded (w573Q+1) w573U :=
  prime_power_adjacent_window_both w573Q 0 w573P 529 w573Q w573U 2 5
    w573PrimeQ w573PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w573Complete : intervalExcluded 2 w573U :=
  intervalExcluded_join _ _ _ _ w572Complete w573Window (by decide +kernel)
theorem gap_at_least_three_w573 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w573U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w573Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w573PrimeQ
#print axioms w573Window
#print axioms gap_at_least_three_w573
end Erdos287
