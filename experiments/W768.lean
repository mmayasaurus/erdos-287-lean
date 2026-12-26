module
public import W767
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w768P : Nat := 3381551
def w768H : Nat := w768P^519
def w768N : Nat := 4*w768H
def w768Q : Nat := w768N-1
def w768U : Nat := 13590*(w768Q/5000)
private theorem w768BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w768BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w768BasePrime67631 : Nat.Prime 67631 := by norm_num
private theorem w768BasePrime3381551 : Nat.Prime 3381551 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(5,2),(67631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w768BasePrime2 | exact w768BasePrime5 | exact w768BasePrime67631
  · decide +kernel
theorem w768PrimeP : w768P.Prime := w768BasePrime3381551
theorem w768PrimeQ : w768Q.Prime :=
  companion_pair_pocklington w768P 519 w768Q w768N 3 11260 w768PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w768Window : intervalExcluded (w768Q+1) w768U :=
  prime_power_adjacent_window_both w768Q 0 w768P 518 w768Q w768U 2 10
    w768PrimeQ w768PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w768Complete : intervalExcluded 2 w768U :=
  intervalExcluded_join _ _ _ _ w767Complete w768Window (by decide +kernel)
theorem gap_at_least_three_w768 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w768U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w768Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w768PrimeQ
#print axioms w768Window
#print axioms gap_at_least_three_w768
end Erdos287
