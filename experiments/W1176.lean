module
public import W1175
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1176P : Nat := 262993613
def w1176H : Nat := w1176P^412
def w1176N : Nat := 2*w1176H
def w1176Q : Nat := w1176N-1
def w1176U : Nat := 13590*(w1176Q/5000)
private theorem w1176BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1176BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1176BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1176BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1176BasePrime3607 : Nat.Prime 3607 := by norm_num
private theorem w1176BasePrime9392629 : Nat.Prime 9392629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(31,1),(3607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1176BasePrime2 | exact w1176BasePrime3 | exact w1176BasePrime7 | exact w1176BasePrime31 | exact w1176BasePrime3607
  · decide +kernel
private theorem w1176BasePrime262993613 : Nat.Prime 262993613 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(9392629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1176BasePrime2 | exact w1176BasePrime7 | exact w1176BasePrime9392629
  · decide +kernel
theorem w1176PrimeP : w1176P.Prime := w1176BasePrime262993613
theorem w1176PrimeQ : w1176Q.Prime :=
  companion_pair_pocklington w1176P 412 w1176Q w1176N 9 11526 w1176PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1176Window : intervalExcluded (w1176Q+1) w1176U :=
  prime_power_adjacent_window_both w1176Q 0 w1176P 411 w1176Q w1176U 2 5
    w1176PrimeQ w1176PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1176Complete : intervalExcluded 2 w1176U :=
  intervalExcluded_join _ _ _ _ w1175Complete w1176Window (by decide +kernel)
theorem gap_at_least_three_w1176 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1176U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1176Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1176PrimeQ
#print axioms w1176Window
#print axioms gap_at_least_three_w1176
end Erdos287
