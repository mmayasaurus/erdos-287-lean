module
public import W1260
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1261P : Nat := 1940001829
def w1261H : Nat := w1261P^375
def w1261N : Nat := 2*w1261H
def w1261Q : Nat := w1261N-1
def w1261U : Nat := 13590*(w1261Q/5000)
private theorem w1261BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1261BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1261BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1261BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w1261BasePrime6263 : Nat.Prime 6263 := by norm_num
private theorem w1261BasePrime1940001829 : Nat.Prime 1940001829 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,1),(83,1),(311,1),(6263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1261BasePrime2 | exact w1261BasePrime3 | exact w1261BasePrime83 | exact w1261BasePrime311 | exact w1261BasePrime6263
  · decide +kernel
theorem w1261PrimeP : w1261P.Prime := w1261BasePrime1940001829
theorem w1261PrimeQ : w1261Q.Prime :=
  companion_pair_pocklington w1261P 375 w1261Q w1261N 3 11573 w1261PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1261Window : intervalExcluded (w1261Q+1) w1261U :=
  prime_power_adjacent_window_both w1261Q 0 w1261P 374 w1261Q w1261U 2 5
    w1261PrimeQ w1261PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1261Complete : intervalExcluded 2 w1261U :=
  intervalExcluded_join _ _ _ _ w1260Complete w1261Window (by decide +kernel)
theorem gap_at_least_three_w1261 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1261U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1261Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1261PrimeQ
#print axioms w1261Window
#print axioms gap_at_least_three_w1261
end Erdos287
