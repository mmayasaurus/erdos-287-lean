module
public import W274
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w275P : Nat := 4220353
def w275H : Nat := w275P^498
def w275N : Nat := 6*w275H
def w275Q : Nat := w275N-1
def w275U : Nat := 13590*(w275Q/5000)
private theorem w275BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w275BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w275BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w275BasePrime431 : Nat.Prime 431 := by norm_num
private theorem w275BasePrime4220353 : Nat.Prime 4220353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,6),(3,2),(17,1),(431,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w275BasePrime2 | exact w275BasePrime3 | exact w275BasePrime17 | exact w275BasePrime431
  · decide +kernel
theorem w275PrimeP : w275P.Prime := w275BasePrime4220353
theorem w275PrimeQ : w275Q.Prime :=
  companion_pair_pocklington w275P 498 w275Q w275N 3 10965 w275PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w275Window : intervalExcluded (w275Q+1) w275U :=
  prime_power_adjacent_window_both w275Q 0 w275P 497 w275Q w275U 2 16
    w275PrimeQ w275PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w275Complete : intervalExcluded 2 w275U :=
  intervalExcluded_join _ _ _ _ w274Complete w275Window (by decide +kernel)
theorem gap_at_least_three_w275 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w275U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w275Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w275PrimeQ
#print axioms w275Window
#print axioms gap_at_least_three_w275
end Erdos287
