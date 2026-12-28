module
public import W1165
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1166P : Nat := 15040303
def w1166H : Nat := w1166P^483
def w1166N : Nat := 2*w1166H
def w1166Q : Nat := w1166N-1
def w1166U : Nat := 13590*(w1166Q/5000)
private theorem w1166BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1166BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1166BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1166BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w1166BasePrime2506717 : Nat.Prime 2506717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(179,1),(389,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1166BasePrime2 | exact w1166BasePrime3 | exact w1166BasePrime179 | exact w1166BasePrime389
  · decide +kernel
private theorem w1166BasePrime15040303 : Nat.Prime 15040303 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(2506717,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1166BasePrime2 | exact w1166BasePrime3 | exact w1166BasePrime2506717
  · decide +kernel
theorem w1166PrimeP : w1166P.Prime := w1166BasePrime15040303
theorem w1166PrimeQ : w1166Q.Prime :=
  companion_pair_pocklington w1166P 483 w1166Q w1166N 3 11518 w1166PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1166Window : intervalExcluded (w1166Q+1) w1166U :=
  prime_power_adjacent_window_both w1166Q 0 w1166P 482 w1166Q w1166U 2 5
    w1166PrimeQ w1166PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1166Complete : intervalExcluded 2 w1166U :=
  intervalExcluded_join _ _ _ _ w1165Complete w1166Window (by decide +kernel)
theorem gap_at_least_three_w1166 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1166U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1166Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1166PrimeQ
#print axioms w1166Window
#print axioms gap_at_least_three_w1166
end Erdos287
