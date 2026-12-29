module
public import W1269
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1270P : Nat := 18177503
def w1270H : Nat := w1270P^480
def w1270N : Nat := 2*w1270H
def w1270Q : Nat := w1270N-1
def w1270U : Nat := 13590*(w1270Q/5000)
private theorem w1270BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1270BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1270BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1270BasePrime19379 : Nat.Prime 19379 := by norm_num
private theorem w1270BasePrime18177503 : Nat.Prime 18177503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(67,1),(19379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1270BasePrime2 | exact w1270BasePrime7 | exact w1270BasePrime67 | exact w1270BasePrime19379
  · decide +kernel
theorem w1270PrimeP : w1270P.Prime := w1270BasePrime18177503
theorem w1270PrimeQ : w1270Q.Prime :=
  companion_pair_pocklington w1270P 480 w1270Q w1270N 17 11578 w1270PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1270Window : intervalExcluded (w1270Q+1) w1270U :=
  prime_power_adjacent_window_both w1270Q 0 w1270P 479 w1270Q w1270U 2 5
    w1270PrimeQ w1270PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1270Complete : intervalExcluded 2 w1270U :=
  intervalExcluded_join _ _ _ _ w1269Complete w1270Window (by decide +kernel)
theorem gap_at_least_three_w1270 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1270U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1270Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1270PrimeQ
#print axioms w1270Window
#print axioms gap_at_least_three_w1270
end Erdos287
