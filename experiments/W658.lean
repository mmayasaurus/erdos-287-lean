module
public import W657
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w658P : Nat := 166695497
def w658H : Nat := w658P^410
def w658N : Nat := 2*w658H
def w658Q : Nat := w658N-1
def w658U : Nat := 13590*(w658Q/5000)
private theorem w658BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w658BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w658BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w658BasePrime1063 : Nat.Prime 1063 := by norm_num
private theorem w658BasePrime1894267 : Nat.Prime 1894267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(11,1),(1063,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w658BasePrime2 | exact w658BasePrime3 | exact w658BasePrime11 | exact w658BasePrime1063
  · decide +kernel
private theorem w658BasePrime166695497 : Nat.Prime 166695497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(1894267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w658BasePrime2 | exact w658BasePrime11 | exact w658BasePrime1894267
  · decide +kernel
theorem w658PrimeP : w658P.Prime := w658BasePrime166695497
theorem w658PrimeQ : w658Q.Prime :=
  companion_pair_pocklington w658P 410 w658Q w658N 3 11201 w658PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w658Window : intervalExcluded (w658Q+1) w658U :=
  prime_power_adjacent_window_both w658Q 0 w658P 409 w658Q w658U 2 5
    w658PrimeQ w658PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w658Complete : intervalExcluded 2 w658U :=
  intervalExcluded_join _ _ _ _ w657Complete w658Window (by decide +kernel)
theorem gap_at_least_three_w658 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w658U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w658Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w658PrimeQ
#print axioms w658Window
#print axioms gap_at_least_three_w658
end Erdos287
