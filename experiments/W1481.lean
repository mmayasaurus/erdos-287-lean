module
public import W1480
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1481P : Nat := 9046547
def w1481H : Nat := w1481P^506
def w1481N : Nat := 6*w1481H
def w1481Q : Nat := w1481N-1
def w1481U : Nat := 13590*(w1481Q/5000)
private theorem w1481BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1481BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1481BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1481BasePrime751 : Nat.Prime 751 := by norm_num
private theorem w1481BasePrime9046547 : Nat.Prime 9046547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(317,1),(751,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1481BasePrime2 | exact w1481BasePrime19 | exact w1481BasePrime317 | exact w1481BasePrime751
  · decide +kernel
theorem w1481PrimeP : w1481P.Prime := w1481BasePrime9046547
theorem w1481PrimeQ : w1481Q.Prime :=
  companion_pair_pocklington w1481P 506 w1481Q w1481N 3 11697 w1481PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1481Window : intervalExcluded (w1481Q+1) w1481U :=
  prime_power_adjacent_window_both w1481Q 0 w1481P 505 w1481Q w1481U 2 16
    w1481PrimeQ w1481PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1481Complete : intervalExcluded 2 w1481U :=
  intervalExcluded_join _ _ _ _ w1480Complete w1481Window (by decide +kernel)
theorem gap_at_least_three_w1481 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1481U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1481Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1481PrimeQ
#print axioms w1481Window
#print axioms gap_at_least_three_w1481
end Erdos287
