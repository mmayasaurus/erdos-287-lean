module
public import W1770
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1771P : Nat := 3666979
def w1771H : Nat := w1771P^545
def w1771N : Nat := 2*w1771H
def w1771Q : Nat := w1771N-1
def w1771U : Nat := 13590*(w1771Q/5000)
private theorem w1771BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1771BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1771BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1771BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1771BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1771BasePrime3666979 : Nat.Prime 3666979 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,1),(3,3),(7,1),(89,1),(109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1771BasePrime2 | exact w1771BasePrime3 | exact w1771BasePrime7 | exact w1771BasePrime89 | exact w1771BasePrime109
  · decide +kernel
theorem w1771PrimeP : w1771P.Prime := w1771BasePrime3666979
theorem w1771PrimeQ : w1771Q.Prime :=
  companion_pair_pocklington w1771P 545 w1771Q w1771N 3 11887 w1771PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1771Window : intervalExcluded (w1771Q+1) w1771U :=
  prime_power_adjacent_window_both w1771Q 0 w1771P 544 w1771Q w1771U 2 5
    w1771PrimeQ w1771PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1771Complete : intervalExcluded 2 w1771U :=
  intervalExcluded_join _ _ _ _ w1770Complete w1771Window (by decide +kernel)
theorem gap_at_least_three_w1771 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1771U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1771Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1771PrimeQ
#print axioms w1771Window
#print axioms gap_at_least_three_w1771
end Erdos287
