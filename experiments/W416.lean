module
public import W415
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w416P : Nat := 42323240803
def w416H : Nat := w416P^313
def w416N : Nat := 6*w416H
def w416Q : Nat := w416N-1
def w416U : Nat := 13590*(w416Q/5000)
private theorem w416BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w416BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w416BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w416BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w416BasePrime7561 : Nat.Prime 7561 := by norm_num
private theorem w416BasePrime1451713 : Nat.Prime 1451713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,6),(3,1),(7561,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w416BasePrime2 | exact w416BasePrime3 | exact w416BasePrime7561
  · decide +kernel
private theorem w416BasePrime42323240803 : Nat.Prime 42323240803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(43,1),(113,1),(1451713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w416BasePrime2 | exact w416BasePrime3 | exact w416BasePrime43 | exact w416BasePrime113 | exact w416BasePrime1451713
  · decide +kernel
theorem w416PrimeP : w416P.Prime := w416BasePrime42323240803
theorem w416PrimeQ : w416Q.Prime :=
  companion_pair_pocklington w416P 313 w416Q w416N 3 11053 w416PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w416Window : intervalExcluded (w416Q+1) w416U :=
  prime_power_adjacent_window_both w416Q 0 w416P 312 w416Q w416U 2 16
    w416PrimeQ w416PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w416Complete : intervalExcluded 2 w416U :=
  intervalExcluded_join _ _ _ _ w415Complete w416Window (by decide +kernel)
theorem gap_at_least_three_w416 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w416U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w416Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w416PrimeQ
#print axioms w416Window
#print axioms gap_at_least_three_w416
end Erdos287
