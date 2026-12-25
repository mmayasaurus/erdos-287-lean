module
public import W534
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w535P : Nat := 174757591
def w535H : Nat := w535P^406
def w535N : Nat := 2*w535H
def w535Q : Nat := w535N-1
def w535U : Nat := 13590*(w535Q/5000)
private theorem w535BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w535BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w535BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w535BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w535BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w535BasePrime6451 : Nat.Prime 6451 := by norm_num
private theorem w535BasePrime174757591 : Nat.Prime 174757591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,1),(7,1),(43,1),(6451,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w535BasePrime2 | exact w535BasePrime3 | exact w535BasePrime5 | exact w535BasePrime7 | exact w535BasePrime43 | exact w535BasePrime6451
  · decide +kernel
theorem w535PrimeP : w535P.Prime := w535BasePrime174757591
theorem w535PrimeQ : w535Q.Prime :=
  companion_pair_pocklington w535P 406 w535Q w535N 15 11119 w535PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w535Window : intervalExcluded (w535Q+1) w535U :=
  prime_power_adjacent_window_both w535Q 0 w535P 405 w535Q w535U 2 5
    w535PrimeQ w535PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w535Complete : intervalExcluded 2 w535U :=
  intervalExcluded_join _ _ _ _ w534Complete w535Window (by decide +kernel)
theorem gap_at_least_three_w535 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w535U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w535Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w535PrimeQ
#print axioms w535Window
#print axioms gap_at_least_three_w535
end Erdos287
