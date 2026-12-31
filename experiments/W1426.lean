module
public import W1425
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1426P : Nat := 14796713
def w1426H : Nat := w1426P^490
def w1426N : Nat := 2*w1426H
def w1426Q : Nat := w1426N-1
def w1426U : Nat := 13590*(w1426Q/5000)
private theorem w1426BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1426BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1426BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1426BasePrime2017 : Nat.Prime 2017 := by norm_num
private theorem w1426BasePrime14796713 : Nat.Prime 14796713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(131,1),(2017,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1426BasePrime2 | exact w1426BasePrime7 | exact w1426BasePrime131 | exact w1426BasePrime2017
  · decide +kernel
theorem w1426PrimeP : w1426P.Prime := w1426BasePrime14796713
theorem w1426PrimeQ : w1426Q.Prime :=
  companion_pair_pocklington w1426P 490 w1426Q w1426N 3 11674 w1426PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1426Window : intervalExcluded (w1426Q+1) w1426U :=
  prime_power_adjacent_window_both w1426Q 0 w1426P 489 w1426Q w1426U 2 5
    w1426PrimeQ w1426PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1426Complete : intervalExcluded 2 w1426U :=
  intervalExcluded_join _ _ _ _ w1425Complete w1426Window (by decide +kernel)
theorem gap_at_least_three_w1426 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1426U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1426Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1426PrimeQ
#print axioms w1426Window
#print axioms gap_at_least_three_w1426
end Erdos287
