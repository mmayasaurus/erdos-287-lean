module
public import W1736
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1737P : Nat := 14007258631
def w1737H : Nat := w1737P^352
def w1737N : Nat := 2*w1737H
def w1737Q : Nat := w1737N-1
def w1737U : Nat := 13590*(w1737Q/5000)
private theorem w1737BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1737BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1737BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1737BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1737BasePrime677 : Nat.Prime 677 := by norm_num
private theorem w1737BasePrime13523 : Nat.Prime 13523 := by norm_num
private theorem w1737BasePrime14007258631 : Nat.Prime 14007258631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(5,1),(17,1),(677,1),(13523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1737BasePrime2 | exact w1737BasePrime3 | exact w1737BasePrime5 | exact w1737BasePrime17 | exact w1737BasePrime677 | exact w1737BasePrime13523
  · decide +kernel
theorem w1737PrimeP : w1737P.Prime := w1737BasePrime14007258631
theorem w1737PrimeQ : w1737Q.Prime :=
  companion_pair_pocklington w1737P 352 w1737Q w1737N 5 11867 w1737PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1737Window : intervalExcluded (w1737Q+1) w1737U :=
  prime_power_adjacent_window_both w1737Q 0 w1737P 351 w1737Q w1737U 2 5
    w1737PrimeQ w1737PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1737Complete : intervalExcluded 2 w1737U :=
  intervalExcluded_join _ _ _ _ w1736Complete w1737Window (by decide +kernel)
theorem gap_at_least_three_w1737 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1737U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1737Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1737PrimeQ
#print axioms w1737Window
#print axioms gap_at_least_three_w1737
end Erdos287
