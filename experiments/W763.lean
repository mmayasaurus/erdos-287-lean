module
public import W762
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w763P : Nat := 7450117
def w763H : Nat := w763P^493
def w763N : Nat := 6*w763H
def w763Q : Nat := w763N-1
def w763U : Nat := 13590*(w763Q/5000)
private theorem w763BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w763BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w763BasePrime383 : Nat.Prime 383 := by norm_num
private theorem w763BasePrime1621 : Nat.Prime 1621 := by norm_num
private theorem w763BasePrime7450117 : Nat.Prime 7450117 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(383,1),(1621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w763BasePrime2 | exact w763BasePrime3 | exact w763BasePrime383 | exact w763BasePrime1621
  · decide +kernel
theorem w763PrimeP : w763P.Prime := w763BasePrime7450117
theorem w763PrimeQ : w763Q.Prime :=
  companion_pair_pocklington w763P 493 w763Q w763N 4 11259 w763PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w763Window : intervalExcluded (w763Q+1) w763U :=
  prime_power_adjacent_window_both w763Q 0 w763P 492 w763Q w763U 2 16
    w763PrimeQ w763PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w763Complete : intervalExcluded 2 w763U :=
  intervalExcluded_join _ _ _ _ w762Complete w763Window (by decide +kernel)
theorem gap_at_least_three_w763 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w763U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w763Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w763PrimeQ
#print axioms w763Window
#print axioms gap_at_least_three_w763
end Erdos287
