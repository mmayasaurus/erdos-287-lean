module
public import W986
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w987P : Nat := 821017583
def w987H : Nat := w987P^385
def w987N : Nat := 6*w987H
def w987Q : Nat := w987N-1
def w987U : Nat := 13590*(w987Q/5000)
private theorem w987BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w987BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w987BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w987BasePrime877 : Nat.Prime 877 := by norm_num
private theorem w987BasePrime6079 : Nat.Prime 6079 := by norm_num
private theorem w987BasePrime821017583 : Nat.Prime 821017583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(7,1),(11,1),(877,1),(6079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w987BasePrime2 | exact w987BasePrime7 | exact w987BasePrime11 | exact w987BasePrime877 | exact w987BasePrime6079
  · decide +kernel
theorem w987PrimeP : w987P.Prime := w987BasePrime821017583
theorem w987PrimeQ : w987Q.Prime :=
  companion_pair_pocklington w987P 385 w987Q w987N 3 11405 w987PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w987Window : intervalExcluded (w987Q+1) w987U :=
  prime_power_adjacent_window_both w987Q 0 w987P 384 w987Q w987U 2 16
    w987PrimeQ w987PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w987Complete : intervalExcluded 2 w987U :=
  intervalExcluded_join _ _ _ _ w986Complete w987Window (by decide +kernel)
theorem gap_at_least_three_w987 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w987U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w987Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w987PrimeQ
#print axioms w987Window
#print axioms gap_at_least_three_w987
end Erdos287
