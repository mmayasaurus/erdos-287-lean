module
public import W1631
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1632P : Nat := 37132853
def w1632H : Nat := w1632P^469
def w1632N : Nat := 6*w1632H
def w1632Q : Nat := w1632N-1
def w1632U : Nat := 13590*(w1632Q/5000)
private theorem w1632BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1632BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1632BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1632BasePrime859 : Nat.Prime 859 := by norm_num
private theorem w1632BasePrime37132853 : Nat.Prime 37132853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(101,1),(107,1),(859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1632BasePrime2 | exact w1632BasePrime101 | exact w1632BasePrime107 | exact w1632BasePrime859
  · decide +kernel
theorem w1632PrimeP : w1632P.Prime := w1632BasePrime37132853
theorem w1632PrimeQ : w1632Q.Prime :=
  companion_pair_pocklington w1632P 469 w1632Q w1632N 3 11798 w1632PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1632Window : intervalExcluded (w1632Q+1) w1632U :=
  prime_power_adjacent_window_both w1632Q 0 w1632P 468 w1632Q w1632U 2 16
    w1632PrimeQ w1632PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1632Complete : intervalExcluded 2 w1632U :=
  intervalExcluded_join _ _ _ _ w1631Complete w1632Window (by decide +kernel)
theorem gap_at_least_three_w1632 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1632U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1632Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1632PrimeQ
#print axioms w1632Window
#print axioms gap_at_least_three_w1632
end Erdos287
