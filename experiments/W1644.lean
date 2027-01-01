module
public import W1643
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1644P : Nat := 288060811943
def w1644H : Nat := w1644P^310
def w1644N : Nat := 2*w1644H
def w1644Q : Nat := w1644N-1
def w1644U : Nat := 13590*(w1644Q/5000)
private theorem w1644BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1644BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1644BasePrime599 : Nat.Prime 599 := by norm_num
private theorem w1644BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1644BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1644BasePrime18797 : Nat.Prime 18797 := by norm_num
private theorem w1644BasePrime1466167 : Nat.Prime 1466167 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(18797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1644BasePrime2 | exact w1644BasePrime3 | exact w1644BasePrime13 | exact w1644BasePrime18797
  · decide +kernel
private theorem w1644BasePrime5864669 : Nat.Prime 5864669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1466167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1644BasePrime2 | exact w1644BasePrime1466167
  · decide +kernel
private theorem w1644BasePrime288060811943 : Nat.Prime 288060811943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(41,1),(599,1),(5864669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1644BasePrime2 | exact w1644BasePrime41 | exact w1644BasePrime599 | exact w1644BasePrime5864669
  · decide +kernel
theorem w1644PrimeP : w1644P.Prime := w1644BasePrime288060811943
theorem w1644PrimeQ : w1644Q.Prime :=
  companion_pair_pocklington w1644P 310 w1644Q w1644N 3 11803 w1644PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1644Window : intervalExcluded (w1644Q+1) w1644U :=
  prime_power_adjacent_window_both w1644Q 0 w1644P 309 w1644Q w1644U 2 5
    w1644PrimeQ w1644PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1644Complete : intervalExcluded 2 w1644U :=
  intervalExcluded_join _ _ _ _ w1643Complete w1644Window (by decide +kernel)
theorem gap_at_least_three_w1644 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1644U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1644Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1644PrimeQ
#print axioms w1644Window
#print axioms gap_at_least_three_w1644
end Erdos287
