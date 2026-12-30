module
public import W1384
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1385P : Nat := 10976477
def w1385H : Nat := w1385P^498
def w1385N : Nat := 2*w1385H
def w1385Q : Nat := w1385N-1
def w1385U : Nat := 13590*(w1385Q/5000)
private theorem w1385BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1385BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1385BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1385BasePrime5851 : Nat.Prime 5851 := by norm_num
private theorem w1385BasePrime10976477 : Nat.Prime 10976477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(67,1),(5851,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1385BasePrime2 | exact w1385BasePrime7 | exact w1385BasePrime67 | exact w1385BasePrime5851
  · decide +kernel
theorem w1385PrimeP : w1385P.Prime := w1385BasePrime10976477
theorem w1385PrimeQ : w1385Q.Prime :=
  companion_pair_pocklington w1385P 498 w1385Q w1385N 3 11650 w1385PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1385Window : intervalExcluded (w1385Q+1) w1385U :=
  prime_power_adjacent_window_both w1385Q 0 w1385P 497 w1385Q w1385U 2 5
    w1385PrimeQ w1385PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1385Complete : intervalExcluded 2 w1385U :=
  intervalExcluded_join _ _ _ _ w1384Complete w1385Window (by decide +kernel)
theorem gap_at_least_three_w1385 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1385U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1385Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1385PrimeQ
#print axioms w1385Window
#print axioms gap_at_least_three_w1385
end Erdos287
