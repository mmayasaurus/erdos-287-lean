module
public import W1018
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1019P : Nat := 3161777
def w1019H : Nat := w1019P^529
def w1019N : Nat := 4*w1019H
def w1019Q : Nat := w1019N-1
def w1019U : Nat := 13590*(w1019Q/5000)
private theorem w1019BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1019BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1019BasePrime2707 : Nat.Prime 2707 := by norm_num
private theorem w1019BasePrime3161777 : Nat.Prime 3161777 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(73,1),(2707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1019BasePrime2 | exact w1019BasePrime73 | exact w1019BasePrime2707
  · decide +kernel
theorem w1019PrimeP : w1019P.Prime := w1019BasePrime3161777
theorem w1019PrimeQ : w1019Q.Prime :=
  companion_pair_pocklington w1019P 529 w1019Q w1019N 3 11426 w1019PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1019Window : intervalExcluded (w1019Q+1) w1019U :=
  prime_power_adjacent_window_both w1019Q 0 w1019P 528 w1019Q w1019U 2 10
    w1019PrimeQ w1019PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1019Complete : intervalExcluded 2 w1019U :=
  intervalExcluded_join _ _ _ _ w1018Complete w1019Window (by decide +kernel)
theorem gap_at_least_three_w1019 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1019U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1019Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1019PrimeQ
#print axioms w1019Window
#print axioms gap_at_least_three_w1019
end Erdos287
