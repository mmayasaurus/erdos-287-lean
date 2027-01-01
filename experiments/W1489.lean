module
public import W1488
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1489P : Nat := 306127747
def w1489H : Nat := w1489P^415
def w1489N : Nat := 6*w1489H
def w1489Q : Nat := w1489N-1
def w1489U : Nat := 13590*(w1489Q/5000)
private theorem w1489BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1489BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1489BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1489BasePrime739439 : Nat.Prime 739439 := by norm_num
private theorem w1489BasePrime306127747 : Nat.Prime 306127747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(23,1),(739439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1489BasePrime2 | exact w1489BasePrime3 | exact w1489BasePrime23 | exact w1489BasePrime739439
  · decide +kernel
theorem w1489PrimeP : w1489P.Prime := w1489BasePrime306127747
theorem w1489PrimeQ : w1489Q.Prime :=
  companion_pair_pocklington w1489P 415 w1489Q w1489N 3 11703 w1489PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1489Window : intervalExcluded (w1489Q+1) w1489U :=
  prime_power_adjacent_window_both w1489Q 0 w1489P 414 w1489Q w1489U 2 16
    w1489PrimeQ w1489PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1489Complete : intervalExcluded 2 w1489U :=
  intervalExcluded_join _ _ _ _ w1488Complete w1489Window (by decide +kernel)
theorem gap_at_least_three_w1489 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1489U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1489Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1489PrimeQ
#print axioms w1489Window
#print axioms gap_at_least_three_w1489
end Erdos287
