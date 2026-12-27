module
public import W995
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w996P : Nat := 11731638311
def w996H : Nat := w996P^341
def w996N : Nat := 4*w996H
def w996Q : Nat := w996N-1
def w996U : Nat := 13590*(w996Q/5000)
private theorem w996BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w996BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w996BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w996BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w996BasePrime249397 : Nat.Prime 249397 := by norm_num
private theorem w996BasePrime3990353 : Nat.Prime 3990353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(249397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w996BasePrime2 | exact w996BasePrime249397
  · decide +kernel
private theorem w996BasePrime23942119 : Nat.Prime 23942119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(3990353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w996BasePrime2 | exact w996BasePrime3 | exact w996BasePrime3990353
  · decide +kernel
private theorem w996BasePrime11731638311 : Nat.Prime 11731638311 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,2),(23942119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w996BasePrime2 | exact w996BasePrime5 | exact w996BasePrime7 | exact w996BasePrime23942119
  · decide +kernel
theorem w996PrimeP : w996P.Prime := w996BasePrime11731638311
theorem w996PrimeQ : w996Q.Prime :=
  companion_pair_pocklington w996P 341 w996Q w996N 3 11410 w996PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w996Window : intervalExcluded (w996Q+1) w996U :=
  prime_power_adjacent_window_both w996Q 0 w996P 340 w996Q w996U 2 10
    w996PrimeQ w996PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w996Complete : intervalExcluded 2 w996U :=
  intervalExcluded_join _ _ _ _ w995Complete w996Window (by decide +kernel)
theorem gap_at_least_three_w996 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w996U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w996Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w996PrimeQ
#print axioms w996Window
#print axioms gap_at_least_three_w996
end Erdos287
