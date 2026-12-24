module
public import W297
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w298P : Nat := 1763551
def w298H : Nat := w298P^529
def w298N : Nat := 2*w298H
def w298Q : Nat := w298N-1
def w298U : Nat := 13590*(w298Q/5000)
private theorem w298BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w298BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w298BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w298BasePrime3919 : Nat.Prime 3919 := by norm_num
private theorem w298BasePrime1763551 : Nat.Prime 1763551 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,2),(3919,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w298BasePrime2 | exact w298BasePrime3 | exact w298BasePrime5 | exact w298BasePrime3919
  · decide +kernel
theorem w298PrimeP : w298P.Prime := w298BasePrime1763551
theorem w298PrimeQ : w298Q.Prime :=
  companion_pair_pocklington w298P 529 w298Q w298N 6 10979 w298PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w298Window : intervalExcluded (w298Q+1) w298U :=
  prime_power_adjacent_window_both w298Q 0 w298P 528 w298Q w298U 2 5
    w298PrimeQ w298PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w298Complete : intervalExcluded 2 w298U :=
  intervalExcluded_join _ _ _ _ w297Complete w298Window (by decide +kernel)
theorem gap_at_least_three_w298 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w298U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w298Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w298PrimeQ
#print axioms w298Window
#print axioms gap_at_least_three_w298
end Erdos287
