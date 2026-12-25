module
public import W494
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w495P : Nat := 97454869
def w495H : Nat := w495P^418
def w495N : Nat := 2*w495H
def w495Q : Nat := w495N-1
def w495U : Nat := 13590*(w495Q/5000)
private theorem w495BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w495BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w495BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w495BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w495BasePrime28297 : Nat.Prime 28297 := by norm_num
private theorem w495BasePrime97454869 : Nat.Prime 97454869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(7,1),(41,1),(28297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w495BasePrime2 | exact w495BasePrime3 | exact w495BasePrime7 | exact w495BasePrime41 | exact w495BasePrime28297
  · decide +kernel
theorem w495PrimeP : w495P.Prime := w495BasePrime97454869
theorem w495PrimeQ : w495Q.Prime :=
  companion_pair_pocklington w495P 418 w495Q w495N 9 11095 w495PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w495Window : intervalExcluded (w495Q+1) w495U :=
  prime_power_adjacent_window_both w495Q 0 w495P 417 w495Q w495U 2 5
    w495PrimeQ w495PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w495Complete : intervalExcluded 2 w495U :=
  intervalExcluded_join _ _ _ _ w494Complete w495Window (by decide +kernel)
theorem gap_at_least_three_w495 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w495U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w495Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w495PrimeQ
#print axioms w495Window
#print axioms gap_at_least_three_w495
end Erdos287
