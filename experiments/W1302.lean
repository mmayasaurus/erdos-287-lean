module
public import W1301
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1302P : Nat := 11389023211
def w1302H : Nat := w1302P^347
def w1302N : Nat := 2*w1302H
def w1302Q : Nat := w1302N-1
def w1302U : Nat := 13590*(w1302Q/5000)
private theorem w1302BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1302BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1302BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1302BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w1302BasePrime812921 : Nat.Prime 812921 := by norm_num
private theorem w1302BasePrime11389023211 : Nat.Prime 11389023211 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(467,1),(812921,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1302BasePrime2 | exact w1302BasePrime3 | exact w1302BasePrime5 | exact w1302BasePrime467 | exact w1302BasePrime812921
  · decide +kernel
theorem w1302PrimeP : w1302P.Prime := w1302BasePrime11389023211
theorem w1302PrimeQ : w1302Q.Prime :=
  companion_pair_pocklington w1302P 347 w1302Q w1302N 6 11595 w1302PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1302Window : intervalExcluded (w1302Q+1) w1302U :=
  prime_power_adjacent_window_both w1302Q 0 w1302P 346 w1302Q w1302U 2 5
    w1302PrimeQ w1302PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1302Complete : intervalExcluded 2 w1302U :=
  intervalExcluded_join _ _ _ _ w1301Complete w1302Window (by decide +kernel)
theorem gap_at_least_three_w1302 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1302U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1302Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1302PrimeQ
#print axioms w1302Window
#print axioms gap_at_least_three_w1302
end Erdos287
