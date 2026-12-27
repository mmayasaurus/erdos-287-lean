module
public import W1044
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1045P : Nat := 974647897
def w1045H : Nat := w1045P^383
def w1045N : Nat := 8*w1045H
def w1045Q : Nat := w1045N-1
def w1045U : Nat := 13590*(w1045Q/5000)
private theorem w1045BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1045BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1045BasePrime1033 : Nat.Prime 1033 := by norm_num
private theorem w1045BasePrime39313 : Nat.Prime 39313 := by norm_num
private theorem w1045BasePrime974647897 : Nat.Prime 974647897 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(1033,1),(39313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1045BasePrime2 | exact w1045BasePrime3 | exact w1045BasePrime1033 | exact w1045BasePrime39313
  · decide +kernel
theorem w1045PrimeP : w1045P.Prime := w1045BasePrime974647897
theorem w1045PrimeQ : w1045Q.Prime :=
  companion_pair_pocklington w1045P 383 w1045Q w1045N 3 11441 w1045PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1045Window : intervalExcluded (w1045Q+1) w1045U :=
  prime_power_adjacent_window_both w1045Q 0 w1045P 382 w1045Q w1045U 2 21
    w1045PrimeQ w1045PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1045Complete : intervalExcluded 2 w1045U :=
  intervalExcluded_join _ _ _ _ w1044Complete w1045Window (by decide +kernel)
theorem gap_at_least_three_w1045 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1045U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1045Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1045PrimeQ
#print axioms w1045Window
#print axioms gap_at_least_three_w1045
end Erdos287
