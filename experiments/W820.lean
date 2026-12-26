module
public import W819
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w820P : Nat := 74206217
def w820H : Nat := w820P^432
def w820N : Nat := 2*w820H
def w820Q : Nat := w820N-1
def w820U : Nat := 13590*(w820Q/5000)
private theorem w820BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w820BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w820BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w820BasePrime132511 : Nat.Prime 132511 := by norm_num
private theorem w820BasePrime1325111 : Nat.Prime 1325111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(132511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w820BasePrime2 | exact w820BasePrime5 | exact w820BasePrime132511
  · decide +kernel
private theorem w820BasePrime74206217 : Nat.Prime 74206217 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(1325111,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w820BasePrime2 | exact w820BasePrime7 | exact w820BasePrime1325111
  · decide +kernel
theorem w820PrimeP : w820P.Prime := w820BasePrime74206217
theorem w820PrimeQ : w820Q.Prime :=
  companion_pair_pocklington w820P 432 w820Q w820N 9 11297 w820PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w820Window : intervalExcluded (w820Q+1) w820U :=
  prime_power_adjacent_window_both w820Q 0 w820P 431 w820Q w820U 2 5
    w820PrimeQ w820PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w820Complete : intervalExcluded 2 w820U :=
  intervalExcluded_join _ _ _ _ w819Complete w820Window (by decide +kernel)
theorem gap_at_least_three_w820 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w820U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w820Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w820PrimeQ
#print axioms w820Window
#print axioms gap_at_least_three_w820
end Erdos287
