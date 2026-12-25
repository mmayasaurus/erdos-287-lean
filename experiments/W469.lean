module
public import W468
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w469P : Nat := 39341543
def w469H : Nat := w469P^439
def w469N : Nat := 6*w469H
def w469Q : Nat := w469N-1
def w469U : Nat := 13590*(w469Q/5000)
private theorem w469BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w469BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w469BasePrime634541 : Nat.Prime 634541 := by norm_num
private theorem w469BasePrime39341543 : Nat.Prime 39341543 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(31,1),(634541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w469BasePrime2 | exact w469BasePrime31 | exact w469BasePrime634541
  · decide +kernel
theorem w469PrimeP : w469P.Prime := w469BasePrime39341543
theorem w469PrimeQ : w469Q.Prime :=
  companion_pair_pocklington w469P 439 w469Q w469N 4 11080 w469PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w469Window : intervalExcluded (w469Q+1) w469U :=
  prime_power_adjacent_window_both w469Q 0 w469P 438 w469Q w469U 2 16
    w469PrimeQ w469PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w469Complete : intervalExcluded 2 w469U :=
  intervalExcluded_join _ _ _ _ w468Complete w469Window (by decide +kernel)
theorem gap_at_least_three_w469 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w469U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w469Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w469PrimeQ
#print axioms w469Window
#print axioms gap_at_least_three_w469
end Erdos287
