module
public import W1433
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1434P : Nat := 17605901
def w1434H : Nat := w1434P^485
def w1434N : Nat := 4*w1434H
def w1434Q : Nat := w1434N-1
def w1434U : Nat := 13590*(w1434Q/5000)
private theorem w1434BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1434BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1434BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1434BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1434BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w1434BasePrime17605901 : Nat.Prime 17605901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,2),(13,1),(29,1),(467,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1434BasePrime2 | exact w1434BasePrime5 | exact w1434BasePrime13 | exact w1434BasePrime29 | exact w1434BasePrime467
  · decide +kernel
theorem w1434PrimeP : w1434P.Prime := w1434BasePrime17605901
theorem w1434PrimeQ : w1434Q.Prime :=
  companion_pair_pocklington w1434P 485 w1434Q w1434N 3 11677 w1434PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1434Window : intervalExcluded (w1434Q+1) w1434U :=
  prime_power_adjacent_window_both w1434Q 0 w1434P 484 w1434Q w1434U 2 10
    w1434PrimeQ w1434PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1434Complete : intervalExcluded 2 w1434U :=
  intervalExcluded_join _ _ _ _ w1433Complete w1434Window (by decide +kernel)
theorem gap_at_least_three_w1434 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1434U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1434Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1434PrimeQ
#print axioms w1434Window
#print axioms gap_at_least_three_w1434
end Erdos287
