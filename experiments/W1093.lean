module
public import W1092
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1093P : Nat := 91785247819
def w1093H : Nat := w1093P^315
def w1093N : Nat := 2*w1093H
def w1093Q : Nat := w1093N-1
def w1093U : Nat := 13590*(w1093Q/5000)
private theorem w1093BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1093BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1093BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1093BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1093BasePrime21557 : Nat.Prime 21557 := by norm_num
private theorem w1093BasePrime3621577 : Nat.Prime 3621577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(7,1),(21557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1093BasePrime2 | exact w1093BasePrime3 | exact w1093BasePrime7 | exact w1093BasePrime21557
  · decide +kernel
private theorem w1093BasePrime347671393 : Nat.Prime 347671393 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,1),(3621577,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1093BasePrime2 | exact w1093BasePrime3 | exact w1093BasePrime3621577
  · decide +kernel
private theorem w1093BasePrime1390685573 : Nat.Prime 1390685573 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(347671393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1093BasePrime2 | exact w1093BasePrime347671393
  · decide +kernel
private theorem w1093BasePrime91785247819 : Nat.Prime 91785247819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(1390685573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1093BasePrime2 | exact w1093BasePrime3 | exact w1093BasePrime11 | exact w1093BasePrime1390685573
  · decide +kernel
theorem w1093PrimeP : w1093P.Prime := w1093BasePrime91785247819
theorem w1093PrimeQ : w1093Q.Prime :=
  companion_pair_pocklington w1093P 315 w1093Q w1093N 3 11474 w1093PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1093Window : intervalExcluded (w1093Q+1) w1093U :=
  prime_power_adjacent_window_both w1093Q 0 w1093P 314 w1093Q w1093U 2 5
    w1093PrimeQ w1093PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1093Complete : intervalExcluded 2 w1093U :=
  intervalExcluded_join _ _ _ _ w1092Complete w1093Window (by decide +kernel)
theorem gap_at_least_three_w1093 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1093U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1093Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1093PrimeQ
#print axioms w1093Window
#print axioms gap_at_least_three_w1093
end Erdos287
