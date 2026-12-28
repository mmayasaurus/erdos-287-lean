module
public import W1140
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1141P : Nat := 8946737
def w1141H : Nat := w1141P^498
def w1141N : Nat := 6*w1141H
def w1141Q : Nat := w1141N-1
def w1141U : Nat := 13590*(w1141Q/5000)
private theorem w1141BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1141BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1141BasePrime6737 : Nat.Prime 6737 := by norm_num
private theorem w1141BasePrime8946737 : Nat.Prime 8946737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(83,1),(6737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1141BasePrime2 | exact w1141BasePrime83 | exact w1141BasePrime6737
  · decide +kernel
theorem w1141PrimeP : w1141P.Prime := w1141BasePrime8946737
theorem w1141PrimeQ : w1141Q.Prime :=
  companion_pair_pocklington w1141P 498 w1141Q w1141N 3 11504 w1141PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1141Window : intervalExcluded (w1141Q+1) w1141U :=
  prime_power_adjacent_window_both w1141Q 0 w1141P 497 w1141Q w1141U 2 16
    w1141PrimeQ w1141PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1141Complete : intervalExcluded 2 w1141U :=
  intervalExcluded_join _ _ _ _ w1140Complete w1141Window (by decide +kernel)
theorem gap_at_least_three_w1141 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1141U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1141Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1141PrimeQ
#print axioms w1141Window
#print axioms gap_at_least_three_w1141
end Erdos287
