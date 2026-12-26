module
public import W722
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w723P : Nat := 107648449
def w723H : Nat := w723P^421
def w723N : Nat := 2*w723H
def w723Q : Nat := w723N-1
def w723U : Nat := 13590*(w723Q/5000)
private theorem w723BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w723BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w723BasePrime560669 : Nat.Prime 560669 := by norm_num
private theorem w723BasePrime107648449 : Nat.Prime 107648449 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,6),(3,1),(560669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w723BasePrime2 | exact w723BasePrime3 | exact w723BasePrime560669
  · decide +kernel
theorem w723PrimeP : w723P.Prime := w723BasePrime107648449
theorem w723PrimeQ : w723Q.Prime :=
  companion_pair_pocklington w723P 421 w723Q w723N 3 11236 w723PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w723Window : intervalExcluded (w723Q+1) w723U :=
  prime_power_adjacent_window_both w723Q 0 w723P 420 w723Q w723U 2 5
    w723PrimeQ w723PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w723Complete : intervalExcluded 2 w723U :=
  intervalExcluded_join _ _ _ _ w722Complete w723Window (by decide +kernel)
theorem gap_at_least_three_w723 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w723U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w723Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w723PrimeQ
#print axioms w723Window
#print axioms gap_at_least_three_w723
end Erdos287
