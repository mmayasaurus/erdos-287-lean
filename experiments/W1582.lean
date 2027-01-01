module
public import W1581
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1582P : Nat := 86907671
def w1582H : Nat := w1582P^446
def w1582N : Nat := 2*w1582H
def w1582Q : Nat := w1582N-1
def w1582U : Nat := 13590*(w1582Q/5000)
private theorem w1582BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1582BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1582BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1582BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1582BasePrime206923 : Nat.Prime 206923 := by norm_num
private theorem w1582BasePrime8690767 : Nat.Prime 8690767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(206923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1582BasePrime2 | exact w1582BasePrime3 | exact w1582BasePrime7 | exact w1582BasePrime206923
  · decide +kernel
private theorem w1582BasePrime86907671 : Nat.Prime 86907671 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(8690767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1582BasePrime2 | exact w1582BasePrime5 | exact w1582BasePrime8690767
  · decide +kernel
theorem w1582PrimeP : w1582P.Prime := w1582BasePrime86907671
theorem w1582PrimeQ : w1582Q.Prime :=
  companion_pair_pocklington w1582P 446 w1582Q w1582N 5 11765 w1582PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1582Window : intervalExcluded (w1582Q+1) w1582U :=
  prime_power_adjacent_window_both w1582Q 0 w1582P 445 w1582Q w1582U 2 5
    w1582PrimeQ w1582PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1582Complete : intervalExcluded 2 w1582U :=
  intervalExcluded_join _ _ _ _ w1581Complete w1582Window (by decide +kernel)
theorem gap_at_least_three_w1582 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1582U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1582Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1582PrimeQ
#print axioms w1582Window
#print axioms gap_at_least_three_w1582
end Erdos287
