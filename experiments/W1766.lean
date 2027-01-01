module
public import W1765
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1766P : Nat := 3545831
def w1766H : Nat := w1766P^546
def w1766N : Nat := 2*w1766H
def w1766Q : Nat := w1766N-1
def w1766U : Nat := 13590*(w1766Q/5000)
private theorem w1766BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1766BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1766BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1766BasePrime12227 : Nat.Prime 12227 := by norm_num
private theorem w1766BasePrime3545831 : Nat.Prime 3545831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(29,1),(12227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1766BasePrime2 | exact w1766BasePrime5 | exact w1766BasePrime29 | exact w1766BasePrime12227
  · decide +kernel
theorem w1766PrimeP : w1766P.Prime := w1766BasePrime3545831
theorem w1766PrimeQ : w1766Q.Prime :=
  companion_pair_pocklington w1766P 546 w1766Q w1766N 17 11882 w1766PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1766Window : intervalExcluded (w1766Q+1) w1766U :=
  prime_power_adjacent_window_both w1766Q 0 w1766P 545 w1766Q w1766U 2 5
    w1766PrimeQ w1766PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1766Complete : intervalExcluded 2 w1766U :=
  intervalExcluded_join _ _ _ _ w1765Complete w1766Window (by decide +kernel)
theorem gap_at_least_three_w1766 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1766U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1766Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1766PrimeQ
#print axioms w1766Window
#print axioms gap_at_least_three_w1766
end Erdos287
