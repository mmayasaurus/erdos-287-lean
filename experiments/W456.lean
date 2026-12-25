module
public import W455
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w456P : Nat := 731292017
def w456H : Nat := w456P^376
def w456N : Nat := 2*w456H
def w456Q : Nat := w456N-1
def w456U : Nat := 13590*(w456Q/5000)
private theorem w456BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w456BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w456BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w456BasePrime502261 : Nat.Prime 502261 := by norm_num
private theorem w456BasePrime731292017 : Nat.Prime 731292017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(7,1),(13,1),(502261,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w456BasePrime2 | exact w456BasePrime7 | exact w456BasePrime13 | exact w456BasePrime502261
  · decide +kernel
theorem w456PrimeP : w456P.Prime := w456BasePrime731292017
theorem w456PrimeQ : w456Q.Prime :=
  companion_pair_pocklington w456P 376 w456Q w456N 21 11074 w456PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w456Window : intervalExcluded (w456Q+1) w456U :=
  prime_power_adjacent_window_both w456Q 0 w456P 375 w456Q w456U 2 5
    w456PrimeQ w456PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w456Complete : intervalExcluded 2 w456U :=
  intervalExcluded_join _ _ _ _ w455Complete w456Window (by decide +kernel)
theorem gap_at_least_three_w456 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w456U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w456Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w456PrimeQ
#print axioms w456Window
#print axioms gap_at_least_three_w456
end Erdos287
