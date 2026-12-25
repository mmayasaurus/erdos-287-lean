module
public import W412
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w413P : Nat := 595998917
def w413H : Nat := w413P^379
def w413N : Nat := 4*w413H
def w413Q : Nat := w413N-1
def w413U : Nat := 13590*(w413Q/5000)
private theorem w413BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w413BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w413BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w413BasePrime166853 : Nat.Prime 166853 := by norm_num
private theorem w413BasePrime595998917 : Nat.Prime 595998917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19,1),(47,1),(166853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w413BasePrime2 | exact w413BasePrime19 | exact w413BasePrime47 | exact w413BasePrime166853
  · decide +kernel
theorem w413PrimeP : w413P.Prime := w413BasePrime595998917
theorem w413PrimeQ : w413Q.Prime :=
  companion_pair_pocklington w413P 379 w413Q w413N 4 11052 w413PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w413Window : intervalExcluded (w413Q+1) w413U :=
  prime_power_adjacent_window_both w413Q 0 w413P 378 w413Q w413U 2 10
    w413PrimeQ w413PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w413Complete : intervalExcluded 2 w413U :=
  intervalExcluded_join _ _ _ _ w412Complete w413Window (by decide +kernel)
theorem gap_at_least_three_w413 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w413U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w413Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w413PrimeQ
#print axioms w413Window
#print axioms gap_at_least_three_w413
end Erdos287
