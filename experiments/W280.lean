module
public import W279
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w280P : Nat := 29407733
def w280H : Nat := w280P^442
def w280N : Nat := 2*w280H
def w280Q : Nat := w280N-1
def w280U : Nat := 13590*(w280Q/5000)
private theorem w280BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w280BasePrime439 : Nat.Prime 439 := by norm_num
private theorem w280BasePrime16747 : Nat.Prime 16747 := by norm_num
private theorem w280BasePrime29407733 : Nat.Prime 29407733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(439,1),(16747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w280BasePrime2 | exact w280BasePrime439 | exact w280BasePrime16747
  · decide +kernel
theorem w280PrimeP : w280P.Prime := w280BasePrime29407733
theorem w280PrimeQ : w280Q.Prime :=
  companion_pair_pocklington w280P 442 w280Q w280N 3 10968 w280PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w280Window : intervalExcluded (w280Q+1) w280U :=
  prime_power_adjacent_window_both w280Q 0 w280P 441 w280Q w280U 2 5
    w280PrimeQ w280PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w280Complete : intervalExcluded 2 w280U :=
  intervalExcluded_join _ _ _ _ w279Complete w280Window (by decide +kernel)
theorem gap_at_least_three_w280 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w280U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w280Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w280PrimeQ
#print axioms w280Window
#print axioms gap_at_least_three_w280
end Erdos287
