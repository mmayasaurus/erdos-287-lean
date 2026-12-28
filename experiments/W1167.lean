module
public import W1166
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1167P : Nat := 399801713
def w1167H : Nat := w1167P^403
def w1167N : Nat := 6*w1167H
def w1167Q : Nat := w1167N-1
def w1167U : Nat := 13590*(w1167Q/5000)
private theorem w1167BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1167BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1167BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1167BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w1167BasePrime1913 : Nat.Prime 1913 := by norm_num
private theorem w1167BasePrime24987607 : Nat.Prime 24987607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(311,1),(1913,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1167BasePrime2 | exact w1167BasePrime3 | exact w1167BasePrime7 | exact w1167BasePrime311 | exact w1167BasePrime1913
  · decide +kernel
private theorem w1167BasePrime399801713 : Nat.Prime 399801713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(24987607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1167BasePrime2 | exact w1167BasePrime24987607
  · decide +kernel
theorem w1167PrimeP : w1167P.Prime := w1167BasePrime399801713
theorem w1167PrimeQ : w1167Q.Prime :=
  companion_pair_pocklington w1167P 403 w1167Q w1167N 4 11520 w1167PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1167Window : intervalExcluded (w1167Q+1) w1167U :=
  prime_power_adjacent_window_both w1167Q 0 w1167P 402 w1167Q w1167U 2 16
    w1167PrimeQ w1167PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1167Complete : intervalExcluded 2 w1167U :=
  intervalExcluded_join _ _ _ _ w1166Complete w1167Window (by decide +kernel)
theorem gap_at_least_three_w1167 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1167U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1167Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1167PrimeQ
#print axioms w1167Window
#print axioms gap_at_least_three_w1167
end Erdos287
