module
public import W1749
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1750P : Nat := 27825683
def w1750H : Nat := w1750P^480
def w1750N : Nat := 2*w1750H
def w1750Q : Nat := w1750N-1
def w1750U : Nat := 13590*(w1750Q/5000)
private theorem w1750BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1750BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1750BasePrime347821 : Nat.Prime 347821 := by norm_num
private theorem w1750BasePrime13912841 : Nat.Prime 13912841 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(347821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1750BasePrime2 | exact w1750BasePrime5 | exact w1750BasePrime347821
  · decide +kernel
private theorem w1750BasePrime27825683 : Nat.Prime 27825683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13912841,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1750BasePrime2 | exact w1750BasePrime13912841
  · decide +kernel
theorem w1750PrimeP : w1750P.Prime := w1750BasePrime27825683
theorem w1750PrimeQ : w1750Q.Prime :=
  companion_pair_pocklington w1750P 480 w1750Q w1750N 35 11873 w1750PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1750Window : intervalExcluded (w1750Q+1) w1750U :=
  prime_power_adjacent_window_both w1750Q 0 w1750P 479 w1750Q w1750U 2 5
    w1750PrimeQ w1750PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1750Complete : intervalExcluded 2 w1750U :=
  intervalExcluded_join _ _ _ _ w1749Complete w1750Window (by decide +kernel)
theorem gap_at_least_three_w1750 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1750U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1750Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1750PrimeQ
#print axioms w1750Window
#print axioms gap_at_least_three_w1750
end Erdos287
