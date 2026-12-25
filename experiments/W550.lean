module
public import W549
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w550P : Nat := 8597143
def w550H : Nat := w550P^483
def w550N : Nat := 2*w550H
def w550Q : Nat := w550N-1
def w550U : Nat := 13590*(w550Q/5000)
private theorem w550BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w550BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w550BasePrime477619 : Nat.Prime 477619 := by norm_num
private theorem w550BasePrime8597143 : Nat.Prime 8597143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(477619,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w550BasePrime2 | exact w550BasePrime3 | exact w550BasePrime477619
  · decide +kernel
theorem w550PrimeP : w550P.Prime := w550BasePrime8597143
theorem w550PrimeQ : w550Q.Prime :=
  companion_pair_pocklington w550P 483 w550Q w550N 3 11129 w550PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w550Window : intervalExcluded (w550Q+1) w550U :=
  prime_power_adjacent_window_both w550Q 0 w550P 482 w550Q w550U 2 5
    w550PrimeQ w550PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w550Complete : intervalExcluded 2 w550U :=
  intervalExcluded_join _ _ _ _ w549Complete w550Window (by decide +kernel)
theorem gap_at_least_three_w550 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w550U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w550Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w550PrimeQ
#print axioms w550Window
#print axioms gap_at_least_three_w550
end Erdos287
