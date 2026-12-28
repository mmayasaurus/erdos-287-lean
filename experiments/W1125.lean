module
public import W1124
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1125P : Nat := 2998013
def w1125H : Nat := w1125P^534
def w1125N : Nat := 2*w1125H
def w1125Q : Nat := w1125N-1
def w1125U : Nat := 13590*(w1125Q/5000)
private theorem w1125BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1125BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1125BasePrime3361 : Nat.Prime 3361 := by norm_num
private theorem w1125BasePrime2998013 : Nat.Prime 2998013 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(223,1),(3361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1125BasePrime2 | exact w1125BasePrime223 | exact w1125BasePrime3361
  · decide +kernel
theorem w1125PrimeP : w1125P.Prime := w1125BasePrime2998013
theorem w1125PrimeQ : w1125Q.Prime :=
  companion_pair_pocklington w1125P 534 w1125Q w1125N 3 11492 w1125PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1125Window : intervalExcluded (w1125Q+1) w1125U :=
  prime_power_adjacent_window_both w1125Q 0 w1125P 533 w1125Q w1125U 2 5
    w1125PrimeQ w1125PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1125Complete : intervalExcluded 2 w1125U :=
  intervalExcluded_join _ _ _ _ w1124Complete w1125Window (by decide +kernel)
theorem gap_at_least_three_w1125 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1125U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1125Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1125PrimeQ
#print axioms w1125Window
#print axioms gap_at_least_three_w1125
end Erdos287
