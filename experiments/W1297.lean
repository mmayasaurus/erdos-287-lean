module
public import W1296
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1297P : Nat := 7374673
def w1297H : Nat := w1297P^508
def w1297N : Nat := 2*w1297H
def w1297Q : Nat := w1297N-1
def w1297U : Nat := 13590*(w1297Q/5000)
private theorem w1297BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1297BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1297BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1297BasePrime397 : Nat.Prime 397 := by norm_num
private theorem w1297BasePrime7374673 : Nat.Prime 7374673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,3),(43,1),(397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1297BasePrime2 | exact w1297BasePrime3 | exact w1297BasePrime43 | exact w1297BasePrime397
  · decide +kernel
theorem w1297PrimeP : w1297P.Prime := w1297BasePrime7374673
theorem w1297PrimeQ : w1297Q.Prime :=
  companion_pair_pocklington w1297P 508 w1297Q w1297N 5 11592 w1297PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1297Window : intervalExcluded (w1297Q+1) w1297U :=
  prime_power_adjacent_window_both w1297Q 0 w1297P 507 w1297Q w1297U 2 5
    w1297PrimeQ w1297PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1297Complete : intervalExcluded 2 w1297U :=
  intervalExcluded_join _ _ _ _ w1296Complete w1297Window (by decide +kernel)
theorem gap_at_least_three_w1297 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1297U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1297Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1297PrimeQ
#print axioms w1297Window
#print axioms gap_at_least_three_w1297
end Erdos287
