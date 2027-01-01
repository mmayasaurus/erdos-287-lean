module
public import W1476
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1477P : Nat := 140701651
def w1477H : Nat := w1477P^432
def w1477N : Nat := 2*w1477H
def w1477Q : Nat := w1477N-1
def w1477U : Nat := 13590*(w1477Q/5000)
private theorem w1477BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1477BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1477BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1477BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1477BasePrime49369 : Nat.Prime 49369 := by norm_num
private theorem w1477BasePrime140701651 : Nat.Prime 140701651 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,2),(19,1),(49369,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1477BasePrime2 | exact w1477BasePrime3 | exact w1477BasePrime5 | exact w1477BasePrime19 | exact w1477BasePrime49369
  · decide +kernel
theorem w1477PrimeP : w1477P.Prime := w1477BasePrime140701651
theorem w1477PrimeQ : w1477Q.Prime :=
  companion_pair_pocklington w1477P 432 w1477Q w1477N 9 11696 w1477PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1477Window : intervalExcluded (w1477Q+1) w1477U :=
  prime_power_adjacent_window_both w1477Q 0 w1477P 431 w1477Q w1477U 2 5
    w1477PrimeQ w1477PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1477Complete : intervalExcluded 2 w1477U :=
  intervalExcluded_join _ _ _ _ w1476Complete w1477Window (by decide +kernel)
theorem gap_at_least_three_w1477 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1477U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1477Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1477PrimeQ
#print axioms w1477Window
#print axioms gap_at_least_three_w1477
end Erdos287
