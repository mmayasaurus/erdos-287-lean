module
public import W1413
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1414P : Nat := 119897333137
def w1414H : Nat := w1414P^317
def w1414N : Nat := 2*w1414H
def w1414Q : Nat := w1414N-1
def w1414U : Nat := 13590*(w1414Q/5000)
private theorem w1414BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1414BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1414BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1414BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1414BasePrime843587 : Nat.Prime 843587 := by norm_num
private theorem w1414BasePrime119897333137 : Nat.Prime 119897333137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,3),(7,1),(47,1),(843587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1414BasePrime2 | exact w1414BasePrime3 | exact w1414BasePrime7 | exact w1414BasePrime47 | exact w1414BasePrime843587
  · decide +kernel
theorem w1414PrimeP : w1414P.Prime := w1414BasePrime119897333137
theorem w1414PrimeQ : w1414Q.Prime :=
  companion_pair_pocklington w1414P 317 w1414Q w1414N 3 11669 w1414PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1414Window : intervalExcluded (w1414Q+1) w1414U :=
  prime_power_adjacent_window_both w1414Q 0 w1414P 316 w1414Q w1414U 2 5
    w1414PrimeQ w1414PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1414Complete : intervalExcluded 2 w1414U :=
  intervalExcluded_join _ _ _ _ w1413Complete w1414Window (by decide +kernel)
theorem gap_at_least_three_w1414 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1414U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1414Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1414PrimeQ
#print axioms w1414Window
#print axioms gap_at_least_three_w1414
end Erdos287
