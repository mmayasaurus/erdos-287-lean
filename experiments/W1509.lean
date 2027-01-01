module
public import W1508
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1509P : Nat := 327473579
def w1509H : Nat := w1509P^414
def w1509N : Nat := 2*w1509H
def w1509Q : Nat := w1509N-1
def w1509U : Nat := 13590*(w1509Q/5000)
private theorem w1509BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1509BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1509BasePrime702733 : Nat.Prime 702733 := by norm_num
private theorem w1509BasePrime327473579 : Nat.Prime 327473579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(233,1),(702733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1509BasePrime2 | exact w1509BasePrime233 | exact w1509BasePrime702733
  · decide +kernel
theorem w1509PrimeP : w1509P.Prime := w1509BasePrime327473579
theorem w1509PrimeQ : w1509Q.Prime :=
  companion_pair_pocklington w1509P 414 w1509Q w1509N 15 11713 w1509PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1509Window : intervalExcluded (w1509Q+1) w1509U :=
  prime_power_adjacent_window_both w1509Q 0 w1509P 413 w1509Q w1509U 2 5
    w1509PrimeQ w1509PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1509Complete : intervalExcluded 2 w1509U :=
  intervalExcluded_join _ _ _ _ w1508Complete w1509Window (by decide +kernel)
theorem gap_at_least_three_w1509 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1509U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1509Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1509PrimeQ
#print axioms w1509Window
#print axioms gap_at_least_three_w1509
end Erdos287
