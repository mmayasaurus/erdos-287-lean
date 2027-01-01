module
public import W1695
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1696P : Nat := 31570397
def w1696H : Nat := w1696P^475
def w1696N : Nat := 6*w1696H
def w1696Q : Nat := w1696N-1
def w1696U : Nat := 13590*(w1696Q/5000)
private theorem w1696BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1696BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1696BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1696BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1696BasePrime569 : Nat.Prime 569 := by norm_num
private theorem w1696BasePrime31570397 : Nat.Prime 31570397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(13,1),(97,1),(569,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1696BasePrime2 | exact w1696BasePrime11 | exact w1696BasePrime13 | exact w1696BasePrime97 | exact w1696BasePrime569
  · decide +kernel
theorem w1696PrimeP : w1696P.Prime := w1696BasePrime31570397
theorem w1696PrimeQ : w1696Q.Prime :=
  companion_pair_pocklington w1696P 475 w1696Q w1696N 3 11837 w1696PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1696Window : intervalExcluded (w1696Q+1) w1696U :=
  prime_power_adjacent_window_both w1696Q 0 w1696P 474 w1696Q w1696U 2 16
    w1696PrimeQ w1696PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1696Complete : intervalExcluded 2 w1696U :=
  intervalExcluded_join _ _ _ _ w1695Complete w1696Window (by decide +kernel)
theorem gap_at_least_three_w1696 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1696U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1696Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1696PrimeQ
#print axioms w1696Window
#print axioms gap_at_least_three_w1696
end Erdos287
