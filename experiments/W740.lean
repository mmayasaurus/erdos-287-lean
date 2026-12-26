module
public import W739
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w740P : Nat := 4730845116083
def w740H : Nat := w740P^267
def w740N : Nat := 6*w740H
def w740Q : Nat := w740N-1
def w740U : Nat := 13590*(w740Q/5000)
private theorem w740BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w740BasePrime811 : Nat.Prime 811 := by norm_num
private theorem w740BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w740BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w740BasePrime1103 : Nat.Prime 1103 := by norm_num
private theorem w740BasePrime11497 : Nat.Prime 11497 := by norm_num
private theorem w740BasePrime2916673931 : Nat.Prime 2916673931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(23,1),(1103,1),(11497,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w740BasePrime2 | exact w740BasePrime5 | exact w740BasePrime23 | exact w740BasePrime1103 | exact w740BasePrime11497
  · decide +kernel
private theorem w740BasePrime4730845116083 : Nat.Prime 4730845116083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(811,1),(2916673931,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w740BasePrime2 | exact w740BasePrime811 | exact w740BasePrime2916673931
  · decide +kernel
theorem w740PrimeP : w740P.Prime := w740BasePrime4730845116083
theorem w740PrimeQ : w740Q.Prime :=
  companion_pair_pocklington w740P 267 w740Q w740N 4 11246 w740PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w740Window : intervalExcluded (w740Q+1) w740U :=
  prime_power_adjacent_window_both w740Q 0 w740P 266 w740Q w740U 2 16
    w740PrimeQ w740PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w740Complete : intervalExcluded 2 w740U :=
  intervalExcluded_join _ _ _ _ w739Complete w740Window (by decide +kernel)
theorem gap_at_least_three_w740 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w740U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w740Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w740PrimeQ
#print axioms w740Window
#print axioms gap_at_least_three_w740
end Erdos287
