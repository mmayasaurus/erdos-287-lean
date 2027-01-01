module
public import W1574
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1575P : Nat := 142794426008231
def w1575H : Nat := w1575P^250
def w1575N : Nat := 8*w1575H
def w1575Q : Nat := w1575N-1
def w1575U : Nat := 13590*(w1575Q/5000)
private theorem w1575BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1575BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1575BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1575BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w1575BasePrime643 : Nat.Prime 643 := by norm_num
private theorem w1575BasePrime709 : Nat.Prime 709 := by norm_num
private theorem w1575BasePrime1549 : Nat.Prime 1549 := by norm_num
private theorem w1575BasePrime142794426008231 : Nat.Prime 142794426008231 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(73,1),(277,1),(643,1),(709,1),(1549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1575BasePrime2 | exact w1575BasePrime5 | exact w1575BasePrime73 | exact w1575BasePrime277 | exact w1575BasePrime643 | exact w1575BasePrime709 | exact w1575BasePrime1549
  · decide +kernel
theorem w1575PrimeP : w1575P.Prime := w1575BasePrime142794426008231
theorem w1575PrimeQ : w1575Q.Prime :=
  companion_pair_pocklington w1575P 250 w1575Q w1575N 3 11760 w1575PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1575Window : intervalExcluded (w1575Q+1) w1575U :=
  prime_power_adjacent_window_both w1575Q 0 w1575P 249 w1575Q w1575U 2 21
    w1575PrimeQ w1575PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1575Complete : intervalExcluded 2 w1575U :=
  intervalExcluded_join _ _ _ _ w1574Complete w1575Window (by decide +kernel)
theorem gap_at_least_three_w1575 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1575U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1575Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1575PrimeQ
#print axioms w1575Window
#print axioms gap_at_least_three_w1575
end Erdos287
