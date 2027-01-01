module
public import W1496
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1497P : Nat := 45267782942951
def w1497H : Nat := w1497P^258
def w1497N : Nat := 2*w1497H
def w1497Q : Nat := w1497N-1
def w1497U : Nat := 13590*(w1497Q/5000)
private theorem w1497BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1497BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1497BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1497BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1497BasePrime15413 : Nat.Prime 15413 := by norm_num
private theorem w1497BasePrime17903 : Nat.Prime 17903 := by norm_num
private theorem w1497BasePrime45267782942951 : Nat.Prime 45267782942951 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,2),(17,1),(193,1),(15413,1),(17903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1497BasePrime2 | exact w1497BasePrime5 | exact w1497BasePrime17 | exact w1497BasePrime193 | exact w1497BasePrime15413 | exact w1497BasePrime17903
  · decide +kernel
theorem w1497PrimeP : w1497P.Prime := w1497BasePrime45267782942951
theorem w1497PrimeQ : w1497Q.Prime :=
  companion_pair_pocklington w1497P 258 w1497Q w1497N 17 11706 w1497PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1497Window : intervalExcluded (w1497Q+1) w1497U :=
  prime_power_adjacent_window_both w1497Q 0 w1497P 257 w1497Q w1497U 2 5
    w1497PrimeQ w1497PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1497Complete : intervalExcluded 2 w1497U :=
  intervalExcluded_join _ _ _ _ w1496Complete w1497Window (by decide +kernel)
theorem gap_at_least_three_w1497 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1497U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1497Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1497PrimeQ
#print axioms w1497Window
#print axioms gap_at_least_three_w1497
end Erdos287
