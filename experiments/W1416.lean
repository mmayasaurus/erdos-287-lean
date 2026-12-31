module
public import W1415
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1416P : Nat := 77967523
def w1416H : Nat := w1416P^445
def w1416N : Nat := 6*w1416H
def w1416Q : Nat := w1416N-1
def w1416U : Nat := 13590*(w1416Q/5000)
private theorem w1416BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1416BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1416BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1416BasePrime1171 : Nat.Prime 1171 := by norm_num
private theorem w1416BasePrime77967523 : Nat.Prime 77967523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,5),(137,1),(1171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1416BasePrime2 | exact w1416BasePrime3 | exact w1416BasePrime137 | exact w1416BasePrime1171
  · decide +kernel
theorem w1416PrimeP : w1416P.Prime := w1416BasePrime77967523
theorem w1416PrimeQ : w1416Q.Prime :=
  companion_pair_pocklington w1416P 445 w1416Q w1416N 3 11670 w1416PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1416Window : intervalExcluded (w1416Q+1) w1416U :=
  prime_power_adjacent_window_both w1416Q 0 w1416P 444 w1416Q w1416U 2 16
    w1416PrimeQ w1416PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1416Complete : intervalExcluded 2 w1416U :=
  intervalExcluded_join _ _ _ _ w1415Complete w1416Window (by decide +kernel)
theorem gap_at_least_three_w1416 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1416U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1416Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1416PrimeQ
#print axioms w1416Window
#print axioms gap_at_least_three_w1416
end Erdos287
