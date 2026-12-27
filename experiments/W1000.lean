module
public import W999
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1000P : Nat := 156941353
def w1000H : Nat := w1000P^419
def w1000N : Nat := 6*w1000H
def w1000Q : Nat := w1000N-1
def w1000U : Nat := 13590*(w1000Q/5000)
private theorem w1000BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1000BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1000BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1000BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1000BasePrime2137 : Nat.Prime 2137 := by norm_num
private theorem w1000BasePrime2179741 : Nat.Prime 2179741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(17,1),(2137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1000BasePrime2 | exact w1000BasePrime3 | exact w1000BasePrime5 | exact w1000BasePrime17 | exact w1000BasePrime2137
  · decide +kernel
private theorem w1000BasePrime156941353 : Nat.Prime 156941353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(2179741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1000BasePrime2 | exact w1000BasePrime3 | exact w1000BasePrime2179741
  · decide +kernel
theorem w1000PrimeP : w1000P.Prime := w1000BasePrime156941353
theorem w1000PrimeQ : w1000Q.Prime :=
  companion_pair_pocklington w1000P 419 w1000Q w1000N 4 11412 w1000PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1000Window : intervalExcluded (w1000Q+1) w1000U :=
  prime_power_adjacent_window_both w1000Q 0 w1000P 418 w1000Q w1000U 2 16
    w1000PrimeQ w1000PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1000Complete : intervalExcluded 2 w1000U :=
  intervalExcluded_join _ _ _ _ w999Complete w1000Window (by decide +kernel)
theorem gap_at_least_three_w1000 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1000U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1000Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1000PrimeQ
#print axioms w1000Window
#print axioms gap_at_least_three_w1000
end Erdos287
