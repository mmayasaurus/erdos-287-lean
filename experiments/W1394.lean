module
public import W1393
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1394P : Nat := 3407329
def w1394H : Nat := w1394P^537
def w1394N : Nat := 2*w1394H
def w1394Q : Nat := w1394N-1
def w1394U : Nat := 13590*(w1394Q/5000)
private theorem w1394BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1394BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1394BasePrime11831 : Nat.Prime 11831 := by norm_num
private theorem w1394BasePrime3407329 : Nat.Prime 3407329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,5),(3,2),(11831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1394BasePrime2 | exact w1394BasePrime3 | exact w1394BasePrime11831
  · decide +kernel
theorem w1394PrimeP : w1394P.Prime := w1394BasePrime3407329
theorem w1394PrimeQ : w1394Q.Prime :=
  companion_pair_pocklington w1394P 537 w1394Q w1394N 3 11656 w1394PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1394Window : intervalExcluded (w1394Q+1) w1394U :=
  prime_power_adjacent_window_both w1394Q 0 w1394P 536 w1394Q w1394U 2 5
    w1394PrimeQ w1394PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1394Complete : intervalExcluded 2 w1394U :=
  intervalExcluded_join _ _ _ _ w1393Complete w1394Window (by decide +kernel)
theorem gap_at_least_three_w1394 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1394U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1394Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1394PrimeQ
#print axioms w1394Window
#print axioms gap_at_least_three_w1394
end Erdos287
