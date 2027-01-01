module
public import W1725
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1726P : Nat := 5998506533
def w1726H : Nat := w1726P^365
def w1726N : Nat := 6*w1726H
def w1726Q : Nat := w1726N-1
def w1726U : Nat := 13590*(w1726Q/5000)
private theorem w1726BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1726BasePrime23293 : Nat.Prime 23293 := by norm_num
private theorem w1726BasePrime64381 : Nat.Prime 64381 := by norm_num
private theorem w1726BasePrime5998506533 : Nat.Prime 5998506533 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23293,1),(64381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1726BasePrime2 | exact w1726BasePrime23293 | exact w1726BasePrime64381
  · decide +kernel
theorem w1726PrimeP : w1726P.Prime := w1726BasePrime5998506533
theorem w1726PrimeQ : w1726Q.Prime :=
  companion_pair_pocklington w1726P 365 w1726Q w1726N 3 11860 w1726PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1726Window : intervalExcluded (w1726Q+1) w1726U :=
  prime_power_adjacent_window_both w1726Q 0 w1726P 364 w1726Q w1726U 2 16
    w1726PrimeQ w1726PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1726Complete : intervalExcluded 2 w1726U :=
  intervalExcluded_join _ _ _ _ w1725Complete w1726Window (by decide +kernel)
theorem gap_at_least_three_w1726 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1726U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1726Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1726PrimeQ
#print axioms w1726Window
#print axioms gap_at_least_three_w1726
end Erdos287
