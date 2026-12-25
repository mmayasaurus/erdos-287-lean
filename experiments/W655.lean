module
public import W654
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w655P : Nat := 3028639
def w655H : Nat := w655P^520
def w655N : Nat := 2*w655H
def w655Q : Nat := w655N-1
def w655U : Nat := 13590*(w655Q/5000)
private theorem w655BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w655BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w655BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w655BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w655BasePrime857 : Nat.Prime 857 := by norm_num
private theorem w655BasePrime3028639 : Nat.Prime 3028639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(31,1),(857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w655BasePrime2 | exact w655BasePrime3 | exact w655BasePrime19 | exact w655BasePrime31 | exact w655BasePrime857
  · decide +kernel
theorem w655PrimeP : w655P.Prime := w655BasePrime3028639
theorem w655PrimeQ : w655Q.Prime :=
  companion_pair_pocklington w655P 520 w655Q w655N 5 11198 w655PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w655Window : intervalExcluded (w655Q+1) w655U :=
  prime_power_adjacent_window_both w655Q 0 w655P 519 w655Q w655U 2 5
    w655PrimeQ w655PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w655Complete : intervalExcluded 2 w655U :=
  intervalExcluded_join _ _ _ _ w654Complete w655Window (by decide +kernel)
theorem gap_at_least_three_w655 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w655U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w655Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w655PrimeQ
#print axioms w655Window
#print axioms gap_at_least_three_w655
end Erdos287
