module
public import W1764
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1765P : Nat := 5587793
def w1765H : Nat := w1765P^530
def w1765N : Nat := 2*w1765H
def w1765Q : Nat := w1765N-1
def w1765U : Nat := 13590*(w1765Q/5000)
private theorem w1765BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1765BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1765BasePrime49891 : Nat.Prime 49891 := by norm_num
private theorem w1765BasePrime5587793 : Nat.Prime 5587793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(7,1),(49891,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1765BasePrime2 | exact w1765BasePrime7 | exact w1765BasePrime49891
  · decide +kernel
theorem w1765PrimeP : w1765P.Prime := w1765BasePrime5587793
theorem w1765PrimeQ : w1765Q.Prime :=
  companion_pair_pocklington w1765P 530 w1765Q w1765N 3 11882 w1765PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1765Window : intervalExcluded (w1765Q+1) w1765U :=
  prime_power_adjacent_window_both w1765Q 0 w1765P 529 w1765Q w1765U 2 5
    w1765PrimeQ w1765PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1765Complete : intervalExcluded 2 w1765U :=
  intervalExcluded_join _ _ _ _ w1764Complete w1765Window (by decide +kernel)
theorem gap_at_least_three_w1765 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1765U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1765Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1765PrimeQ
#print axioms w1765Window
#print axioms gap_at_least_three_w1765
end Erdos287
