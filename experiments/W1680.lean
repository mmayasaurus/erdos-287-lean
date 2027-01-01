module
public import W1679
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1680P : Nat := 3089442187387
def w1680H : Nat := w1680P^285
def w1680N : Nat := 2*w1680H
def w1680Q : Nat := w1680N-1
def w1680U : Nat := 13590*(w1680Q/5000)
private theorem w1680BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1680BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1680BasePrime1399 : Nat.Prime 1399 := by norm_num
private theorem w1680BasePrime11833 : Nat.Prime 11833 := by norm_num
private theorem w1680BasePrime9535315393 : Nat.Prime 9535315393 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,2),(1399,1),(11833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1680BasePrime2 | exact w1680BasePrime3 | exact w1680BasePrime1399 | exact w1680BasePrime11833
  · decide +kernel
private theorem w1680BasePrime57211892359 : Nat.Prime 57211892359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(9535315393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1680BasePrime2 | exact w1680BasePrime3 | exact w1680BasePrime9535315393
  · decide +kernel
private theorem w1680BasePrime3089442187387 : Nat.Prime 3089442187387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(57211892359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1680BasePrime2 | exact w1680BasePrime3 | exact w1680BasePrime57211892359
  · decide +kernel
theorem w1680PrimeP : w1680P.Prime := w1680BasePrime3089442187387
theorem w1680PrimeQ : w1680Q.Prime :=
  companion_pair_pocklington w1680P 285 w1680Q w1680N 3 11827 w1680PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1680Window : intervalExcluded (w1680Q+1) w1680U :=
  prime_power_adjacent_window_both w1680Q 0 w1680P 284 w1680Q w1680U 2 5
    w1680PrimeQ w1680PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1680Complete : intervalExcluded 2 w1680U :=
  intervalExcluded_join _ _ _ _ w1679Complete w1680Window (by decide +kernel)
theorem gap_at_least_three_w1680 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1680U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1680Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1680PrimeQ
#print axioms w1680Window
#print axioms gap_at_least_three_w1680
end Erdos287
