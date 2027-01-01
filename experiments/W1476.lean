module
public import W1475
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1476P : Nat := 2731980325177
def w1476H : Nat := w1476P^283
def w1476N : Nat := 6*w1476H
def w1476Q : Nat := w1476N-1
def w1476U : Nat := 13590*(w1476Q/5000)
private theorem w1476BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1476BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1476BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1476BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w1476BasePrime540677 : Nat.Prime 540677 := by norm_num
private theorem w1476BasePrime2731980325177 : Nat.Prime 2731980325177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,3),(149,1),(157,1),(540677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1476BasePrime2 | exact w1476BasePrime3 | exact w1476BasePrime149 | exact w1476BasePrime157 | exact w1476BasePrime540677
  · decide +kernel
theorem w1476PrimeP : w1476P.Prime := w1476BasePrime2731980325177
theorem w1476PrimeQ : w1476Q.Prime :=
  companion_pair_pocklington w1476P 283 w1476Q w1476N 3 11696 w1476PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1476Window : intervalExcluded (w1476Q+1) w1476U :=
  prime_power_adjacent_window_both w1476Q 0 w1476P 282 w1476Q w1476U 2 16
    w1476PrimeQ w1476PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1476Complete : intervalExcluded 2 w1476U :=
  intervalExcluded_join _ _ _ _ w1475Complete w1476Window (by decide +kernel)
theorem gap_at_least_three_w1476 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1476U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1476Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1476PrimeQ
#print axioms w1476Window
#print axioms gap_at_least_three_w1476
end Erdos287
