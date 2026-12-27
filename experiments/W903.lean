module
public import W902
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w903P : Nat := 112690498673
def w903H : Nat := w903P^309
def w903N : Nat := 6*w903H
def w903Q : Nat := w903N-1
def w903U : Nat := 13590*(w903Q/5000)
private theorem w903BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w903BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w903BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w903BasePrime239 : Nat.Prime 239 := by norm_num
private theorem w903BasePrime9929 : Nat.Prime 9929 := by norm_num
private theorem w903BasePrime66444869 : Nat.Prime 66444869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(239,1),(9929,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w903BasePrime2 | exact w903BasePrime7 | exact w903BasePrime239 | exact w903BasePrime9929
  · decide +kernel
private theorem w903BasePrime132889739 : Nat.Prime 132889739 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(66444869,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w903BasePrime2 | exact w903BasePrime66444869
  · decide +kernel
private theorem w903BasePrime112690498673 : Nat.Prime 112690498673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(53,1),(132889739,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w903BasePrime2 | exact w903BasePrime53 | exact w903BasePrime132889739
  · decide +kernel
theorem w903PrimeP : w903P.Prime := w903BasePrime112690498673
theorem w903PrimeQ : w903Q.Prime :=
  companion_pair_pocklington w903P 309 w903Q w903N 3 11349 w903PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w903Window : intervalExcluded (w903Q+1) w903U :=
  prime_power_adjacent_window_both w903Q 0 w903P 308 w903Q w903U 2 16
    w903PrimeQ w903PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w903Complete : intervalExcluded 2 w903U :=
  intervalExcluded_join _ _ _ _ w902Complete w903Window (by decide +kernel)
theorem gap_at_least_three_w903 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w903U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w903Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w903PrimeQ
#print axioms w903Window
#print axioms gap_at_least_three_w903
end Erdos287
