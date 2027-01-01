module
public import W1532
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1533P : Nat := 3483328483
def w1533H : Nat := w1533P^370
def w1533N : Nat := 2*w1533H
def w1533Q : Nat := w1533N-1
def w1533U : Nat := 13590*(w1533Q/5000)
private theorem w1533BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1533BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1533BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1533BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1533BasePrime30313 : Nat.Prime 30313 := by norm_num
private theorem w1533BasePrime3395057 : Nat.Prime 3395057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(7,1),(30313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1533BasePrime2 | exact w1533BasePrime7 | exact w1533BasePrime30313
  · decide +kernel
private theorem w1533BasePrime3483328483 : Nat.Prime 3483328483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(19,1),(3395057,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1533BasePrime2 | exact w1533BasePrime3 | exact w1533BasePrime19 | exact w1533BasePrime3395057
  · decide +kernel
theorem w1533PrimeP : w1533P.Prime := w1533BasePrime3483328483
theorem w1533PrimeQ : w1533Q.Prime :=
  companion_pair_pocklington w1533P 370 w1533Q w1533N 3 11731 w1533PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1533Window : intervalExcluded (w1533Q+1) w1533U :=
  prime_power_adjacent_window_both w1533Q 0 w1533P 369 w1533Q w1533U 2 5
    w1533PrimeQ w1533PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1533Complete : intervalExcluded 2 w1533U :=
  intervalExcluded_join _ _ _ _ w1532Complete w1533Window (by decide +kernel)
theorem gap_at_least_three_w1533 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1533U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1533Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1533PrimeQ
#print axioms w1533Window
#print axioms gap_at_least_three_w1533
end Erdos287
