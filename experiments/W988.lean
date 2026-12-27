module
public import W987
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w988P : Nat := 11153017
def w988H : Nat := w988P^487
def w988N : Nat := 6*w988H
def w988Q : Nat := w988N-1
def w988U : Nat := 13590*(w988Q/5000)
private theorem w988BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w988BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w988BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w988BasePrime22129 : Nat.Prime 22129 := by norm_num
private theorem w988BasePrime11153017 : Nat.Prime 11153017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(7,1),(22129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w988BasePrime2 | exact w988BasePrime3 | exact w988BasePrime7 | exact w988BasePrime22129
  · decide +kernel
theorem w988PrimeP : w988P.Prime := w988BasePrime11153017
theorem w988PrimeQ : w988Q.Prime :=
  companion_pair_pocklington w988P 487 w988Q w988N 3 11405 w988PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w988Window : intervalExcluded (w988Q+1) w988U :=
  prime_power_adjacent_window_both w988Q 0 w988P 486 w988Q w988U 2 16
    w988PrimeQ w988PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w988Complete : intervalExcluded 2 w988U :=
  intervalExcluded_join _ _ _ _ w987Complete w988Window (by decide +kernel)
theorem gap_at_least_three_w988 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w988U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w988Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w988PrimeQ
#print axioms w988Window
#print axioms gap_at_least_three_w988
end Erdos287
