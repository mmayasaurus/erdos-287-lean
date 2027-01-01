module
public import W1609
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1610P : Nat := 19815109
def w1610H : Nat := w1610P^486
def w1610N : Nat := 2*w1610H
def w1610Q : Nat := w1610N-1
def w1610U : Nat := 13590*(w1610Q/5000)
private theorem w1610BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1610BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1610BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1610BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1610BasePrime1493 : Nat.Prime 1493 := by norm_num
private theorem w1610BasePrime1651259 : Nat.Prime 1651259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(7,1),(79,1),(1493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1610BasePrime2 | exact w1610BasePrime7 | exact w1610BasePrime79 | exact w1610BasePrime1493
  · decide +kernel
private theorem w1610BasePrime19815109 : Nat.Prime 19815109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(1651259,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1610BasePrime2 | exact w1610BasePrime3 | exact w1610BasePrime1651259
  · decide +kernel
theorem w1610PrimeP : w1610P.Prime := w1610BasePrime19815109
theorem w1610PrimeQ : w1610Q.Prime :=
  companion_pair_pocklington w1610P 486 w1610Q w1610N 21 11783 w1610PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1610Window : intervalExcluded (w1610Q+1) w1610U :=
  prime_power_adjacent_window_both w1610Q 0 w1610P 485 w1610Q w1610U 2 5
    w1610PrimeQ w1610PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1610Complete : intervalExcluded 2 w1610U :=
  intervalExcluded_join _ _ _ _ w1609Complete w1610Window (by decide +kernel)
theorem gap_at_least_three_w1610 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1610U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1610Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1610PrimeQ
#print axioms w1610Window
#print axioms gap_at_least_three_w1610
end Erdos287
