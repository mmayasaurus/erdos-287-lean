module
public import W820
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w821P : Nat := 2329729
def w821H : Nat := w821P^534
def w821N : Nat := 2*w821H
def w821Q : Nat := w821N-1
def w821U : Nat := 13590*(w821Q/5000)
private theorem w821BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w821BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w821BasePrime6067 : Nat.Prime 6067 := by norm_num
private theorem w821BasePrime2329729 : Nat.Prime 2329729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,7),(3,1),(6067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w821BasePrime2 | exact w821BasePrime3 | exact w821BasePrime6067
  · decide +kernel
theorem w821PrimeP : w821P.Prime := w821BasePrime2329729
theorem w821PrimeQ : w821Q.Prime :=
  companion_pair_pocklington w821P 534 w821Q w821N 9 11298 w821PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w821Window : intervalExcluded (w821Q+1) w821U :=
  prime_power_adjacent_window_both w821Q 0 w821P 533 w821Q w821U 2 5
    w821PrimeQ w821PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w821Complete : intervalExcluded 2 w821U :=
  intervalExcluded_join _ _ _ _ w820Complete w821Window (by decide +kernel)
theorem gap_at_least_three_w821 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w821U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w821Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w821PrimeQ
#print axioms w821Window
#print axioms gap_at_least_three_w821
end Erdos287
